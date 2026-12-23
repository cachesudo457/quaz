'use strict';
/*
 * Quiz night server.
 * Holds the live game in memory, serves the player page at "/" and (optionally)
 * the host page at "/host". The host page can also live on GitHub Pages and
 * connect here over a websocket at /ws.
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = Number(process.env.PORT) || 3000;
let HOST_KEY = (process.env.HOST_KEY || '').trim();
if (!HOST_KEY) {
  HOST_KEY = crypto.randomBytes(4).toString('hex');
  console.warn('[quiz] HOST_KEY is not set. Using a temporary key: ' + HOST_KEY);
  console.warn('[quiz] Set the HOST_KEY environment variable so the key stays the same after restarts.');
}

const PUBLIC = path.join(__dirname, 'public');
const HOSTDIR = [path.join(__dirname, 'docs'), path.join(__dirname, '..', 'docs')].find(d => fs.existsSync(path.join(d, 'index.html'))) || path.join(__dirname, 'docs');
const BANK = JSON.parse(fs.readFileSync(path.join(__dirname, 'bank.json'), 'utf8')).items;
const AUS = BANK.filter((q) => q.cat === 'Australia');
const NONAUS = BANK.filter((q) => q.cat !== 'Australia');
const BUILTIN_CATS = Array.from(new Set(BANK.map((q) => q.cat))).sort();
const TDB_CATS = [
  [9, 'General Knowledge'], [10, 'Books'], [11, 'Film'], [12, 'Music'], [13, 'Musicals and Theatres'],
  [14, 'Television'], [15, 'Video Games'], [16, 'Board Games'], [17, 'Science and Nature'], [18, 'Computers'],
  [19, 'Mathematics'], [20, 'Mythology'], [21, 'Sports'], [22, 'Geography'], [23, 'History'], [24, 'Politics'],
  [25, 'Art'], [26, 'Celebrities'], [27, 'Animals'], [28, 'Vehicles'], [29, 'Comics'], [30, 'Gadgets'],
  [31, 'Anime and Manga'], [32, 'Cartoons and Animation'],
].map(([id, name]) => ({ id, name }));
const MAX_PLAYERS = 100;

/* ---------- helpers ---------- */
const CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
function genCode() { let s = ''; for (let i = 0; i < 5; i++) s += CODE_CHARS[crypto.randomInt(CODE_CHARS.length)]; return s; }
function normCode(v) { return String(v || '').toUpperCase().replace(/[^A-Z0-9]/g, ''); }
function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; }
function safeEqual(a, b) {
  const x = Buffer.from(String(a)), y = Buffer.from(String(b));
  return x.length === y.length && crypto.timingSafeEqual(x, y);
}
function send(ws, obj) { if (ws && ws.readyState === 1) ws.send(JSON.stringify(obj)); }

/* ---------- questions ---------- */
const usedIds = new Set(); // built-in questions already asked since the server started
const toQ = (q) => ({ k: q.id, cat: q.cat, text: q.text, options: q.options.slice(), correct: q.correct, seconds: q.seconds || 20 });
function builtinQuestions({ cat, diff, n }) {
  const pool = BANK.filter((q) => (!cat || cat === 'all' || q.cat === cat) && (!diff || diff === 'any' || q.diff === diff));
  return shuffle(pool.slice()).slice(0, n).map(toQ);
}
/* Always returns exactly n questions (the bank has more than 30), avoiding repeats.
   Order: the chosen topic + difficulty, then the topic at any difficulty, then anything else.
   Once every question has been used, the memory resets. */
function pickBuiltin({ cat, diff, n, seen, pool }) {
  seen = seen instanceof Set ? seen : new Set();
  const P = pool || BANK;
  const wantCat = (q) => !cat || cat === 'all' || q.cat === cat;
  const wantDiff = (q) => !diff || diff === 'any' || q.diff === diff;
  const chosen = [], note = [];
  const take = (list) => { for (const q of shuffle(list.slice())) { if (chosen.length >= n) return; if (!chosen.includes(q)) chosen.push(q); } };
  let fresh = (q) => !usedIds.has(q.id) && !seen.has(q.id);
  if (P.filter(fresh).length < n) { P.forEach((q) => usedIds.delete(q.id)); seen = new Set(); fresh = (q) => true; note.push('Every question has been used, so they start again.'); }
  take(P.filter((q) => fresh(q) && wantCat(q) && wantDiff(q)));
  const exact = chosen.length;
  take(P.filter((q) => fresh(q) && wantCat(q)));
  take(P.filter(fresh));
  take(P); // only if even unused ones ran out
  if (exact < n && (cat && cat !== 'all' || diff && diff !== 'any')) note.push('Only ' + exact + ' new questions matched, so ' + (n - exact) + ' more were added from other choices.');
  chosen.forEach((q) => usedIds.add(q.id));
  return { qs: shuffle(chosen).map(toQ), note: note.join(' ') };
}
const TDB_SECONDS = { easy: 15, medium: 20, hard: 25 };
function hashText(t) { let h = 2166136261; const s = String(t).toLowerCase().replace(/[^a-z0-9]/g, ''); for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619); } return 't' + (h >>> 0).toString(36); }
function mapOpenTdb(json) {
  if (!json || json.response_code !== 0 || !Array.isArray(json.results)) return [];
  const dec = (v) => decodeURIComponent(String(v));
  return json.results.map((r) => {
    const right = dec(r.correct_answer);
    const options = shuffle([right].concat((r.incorrect_answers || []).map(dec)));
    return { k: hashText(dec(r.question)), cat: dec(r.category), text: dec(r.question), options, correct: options.indexOf(right), seconds: TDB_SECONDS[r.difficulty] || 20 };
  }).filter((q) => q.options.length >= 2 && q.options.length <= 4 && q.correct >= 0);
}
const TDB_BASE = process.env.TDB_BASE || 'https://opentdb.com';
const TDB_GAP = Number(process.env.TDB_GAP) || 5200;
let tdbToken = '';        // session token: Open Trivia DB then never repeats a question for us
let tdbLastCall = 0;
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
async function tdbGet(pathAndQuery) {
  // Open Trivia DB allows about one request every 5 seconds per address
  const wait = tdbLastCall + TDB_GAP - Date.now();
  if (wait > 0) await sleep(wait);
  tdbLastCall = Date.now();
  const ctl = new AbortController();
  const timer = setTimeout(() => ctl.abort(), 8000);
  try {
    const res = await fetch(TDB_BASE + pathAndQuery, { signal: ctl.signal });
    if (!res.ok) throw new Error('HTTP ' + res.status);
    return await res.json();
  } finally { clearTimeout(timer); }
}
async function openTdbQuestions({ cat, diff, n, seen }) {
  if (!tdbToken) {
    try { const t = await tdbGet('/api_token.php?command=request'); if (t && t.token) tdbToken = t.token; } catch (e) { /* works without a token */ }
  }
  let q = '/api.php?amount=' + n + '&type=multiple&encode=url3986';
  if (cat && cat !== 'all' && /^\d+$/.test(String(cat))) q += '&category=' + cat;
  if (diff && diff !== 'any' && /^(easy|medium|hard)$/.test(diff)) q += '&difficulty=' + diff;
  let amount = Math.min(50, n + (seen && seen.size ? 10 : 0));
  for (let attempt = 0; attempt < 4; attempt++) {
    const json = await tdbGet(q.replace(/amount=\d+/, 'amount=' + amount) + (tdbToken ? '&token=' + tdbToken : ''));
    const code = json && json.response_code;
    if (code === 0) { const all = mapOpenTdb(json), seenSet = seen || new Set(); return all.filter((x) => !seenSet.has(x.k)).concat(all.filter((x) => seenSet.has(x.k))).slice(0, n); }
    if (code === 4 && tdbToken) { // every question for this choice was used: start the session over
      try { await tdbGet('/api_token.php?command=reset&token=' + tdbToken); } catch (e) { tdbToken = ''; }
      continue;
    }
    if (code === 1 && amount > 5) { amount = Math.max(5, Math.floor(amount / 2)); continue; } // not enough for that choice
    if (code === 3) { tdbToken = ''; continue; }
    if (code === 5) continue; // rate limited: tdbGet waits before the next try
    break;
  }
  return [];
}
/* Questions for the chosen source and topic, not counting the Australian share. */
async function loadMain(opts, n, seen, pool) {
  const o = { cat: opts.cat, diff: opts.diff, n, seen, pool };
  if (opts.source === 'opentdb') {
    try {
      const qs = await openTdbQuestions(o);
      if (qs.length >= n) return { qs: qs.slice(0, n), note: '' };
      if (qs.length) {
        const extra = pickBuiltin({ cat: 'all', diff: o.diff, n: n - qs.length, seen, pool });
        return { qs: qs.concat(extra.qs), note: 'Open Trivia DB only had ' + qs.length + ' for that choice, so ' + extra.qs.length + ' built-in questions were added.' };
      }
    } catch (e) { console.warn('[quiz] Open Trivia DB failed:', e.message); }
    const fb = pickBuiltin({ cat: 'all', diff: o.diff, n, seen, pool });
    return { qs: fb.qs, note: 'Open Trivia DB did not answer, so built-in questions were used.' };
  }
  return pickBuiltin(o);
}
const AUS_SHARE = { lots: 0.5, some: 0.25, none: 0 };
async function loadQuestions(opts) {
  const n = Math.min(Math.max(parseInt(opts.n, 10) || 10, 1), 30);
  const seen = new Set((Array.isArray(opts.seen) ? opts.seen : []).filter((x) => typeof x === 'string' && x.length <= 14).slice(0, 800));
  const wantAus = opts.source !== 'opentdb' && opts.cat === 'Australia'; // the Australia topic: all Australian
  if (wantAus) return pickBuiltin({ cat: 'Australia', diff: opts.diff, n, seen });
  const share = AUS_SHARE[opts.aus] !== undefined ? AUS_SHARE[opts.aus] : AUS_SHARE.lots;
  const nAus = share > 0 ? Math.min(Math.max(1, Math.round(n * share)), n - (n > 1 ? 1 : 0), AUS.length) : 0;
  const main = await loadMain(opts, n - nAus, seen, NONAUS);
  if (!nAus) return main;
  const aus = pickBuiltin({ cat: 'all', diff: opts.diff, n: nAus, seen, pool: AUS });
  return { qs: shuffle(main.qs.concat(aus.qs)), note: [main.note, aus.note].filter(Boolean).join(' ') };
}

/* ---------- game state ---------- */
let G = newGame();
let hostWs = null;
const meta = new WeakMap(); // ws -> { role, pid }
let token = 0;

function newGame() {
  return { code: genCode(), phase: 'lobby', players: new Map(), deck: [], qIndex: 0, startedAt: 0, seconds: 20, reveal: null, timer: null, loading: false };
}
function playerList() {
  return Array.from(G.players.values()).sort((a, b) => b.pts - a.pts || a.name.localeCompare(b.name));
}
function qView(withCorrect) {
  if (G.phase === 'lobby' || G.phase === 'final' || !G.deck[G.qIndex]) return null;
  const q = G.deck[G.qIndex];
  return { index: G.qIndex, total: G.deck.length, cat: q.cat, text: q.text, options: q.options, seconds: G.seconds, startedAt: G.startedAt };
}
function answeredCount() { let n = 0; G.players.forEach((p) => { if (p.answer) n++; }); return n; }
function hostView() {
  return {
    t: 'state', role: 'host', now: Date.now(), code: G.code, phase: G.phase, loading: G.loading,
    players: playerList().map((p) => ({ id: p.id, name: p.name, pts: p.pts, last: p.last, connected: !!p.ws, answered: !!p.answer })),
    q: qView(), reveal: G.reveal, answered: answeredCount(),
  };
}
function playerView(p) {
  return {
    t: 'state', role: 'player', now: Date.now(), phase: G.phase,
    me: { id: p.id, name: p.name, pts: p.pts, last: p.last, answered: p.answer ? p.answer.c : null },
    players: playerList().map((x) => ({ id: x.id, name: x.name, pts: x.pts, last: x.last })),
    q: qView(), reveal: G.reveal,
  };
}
function sendHost() { send(hostWs, hostView()); }
function sendPlayer(p) { send(p.ws, playerView(p)); }
function broadcast() { sendHost(); G.players.forEach(sendPlayer); }

function clearTimer() { if (G.timer) { clearTimeout(G.timer); G.timer = null; } }
function openQuestion(i) {
  clearTimer();
  const q = G.deck[i];
  G.qIndex = i; G.seconds = q.seconds || 20; G.startedAt = Date.now(); G.reveal = null; G.phase = 'question';
  G.players.forEach((p) => { p.answer = null; p.last = 0; });
  const my = ++token;
  G.timer = setTimeout(() => { if (my === token) reveal(); }, G.seconds * 1000 + 1500);
  broadcast();
}
function reveal() {
  if (G.phase !== 'question') return;
  clearTimer();
  token++;
  const q = G.deck[G.qIndex], limit = G.seconds * 1000;
  const counts = q.options.map(() => 0);
  let answered = 0;
  G.players.forEach((p) => {
    p.last = 0;
    if (p.answer) {
      answered++;
      counts[p.answer.c]++;
      if (p.answer.c === q.correct) {
        const ms = Math.min(Math.max(p.answer.ms, 0), limit);
        p.last = 1000 + Math.round(500 * (1 - ms / limit));
        p.pts += p.last;
      }
    }
  });
  G.reveal = { correct: q.correct, counts, answered };
  G.phase = 'reveal';
  broadcast();
}
function nextQuestion() {
  if (G.phase !== 'reveal' && G.phase !== 'scores') return;
  const i = G.qIndex + 1;
  if (i >= G.deck.length) { clearTimer(); G.phase = 'final'; G.reveal = null; broadcast(); } else openQuestion(i);
}
function resetGame() {
  clearTimer(); token++;
  G.phase = 'lobby'; G.deck = []; G.qIndex = 0; G.reveal = null; G.loading = false;
  G.players.forEach((p) => { p.pts = 0; p.last = 0; p.answer = null; });
  broadcast();
}
function checkAllAnswered() {
  if (G.phase !== 'question') return;
  let connected = 0, done = 0;
  G.players.forEach((p) => { if (p.ws) { connected++; if (p.answer) done++; } });
  if (connected > 0 && done >= connected) {
    const my = token;
    setTimeout(() => { if (my === token && G.phase === 'question') reveal(); }, 800);
  }
}
async function startGame(opts) {
  if (G.phase !== 'lobby' || G.loading) return;
  let connected = 0; G.players.forEach((p) => { if (p.ws) connected++; });
  if (!connected) return send(hostWs, { t: 'toast', msg: 'Wait for at least one player to join.' });
  G.loading = true; sendHost();
  let result;
  try { result = await loadQuestions(opts || {}); } catch (e) { result = { qs: [], note: '' }; }
  G.loading = false;
  if (G.phase !== 'lobby') return;
  if (!result.qs.length) { sendHost(); return send(hostWs, { t: 'toast', msg: 'No questions match those settings.' }); }
  if (result.note) send(hostWs, { t: 'toast', msg: result.note });
  G.deck = result.qs;
  send(hostWs, { t: 'seen', keys: result.qs.map((q) => q.k).filter(Boolean) });
  G.players.forEach((p) => { p.pts = 0; p.last = 0; p.answer = null; });
  openQuestion(0);
}

/* ---------- websocket ---------- */
function handleHost(ws, m) {
  switch (m.t) {
    case 'start': return startGame(m);
    case 'reveal': return reveal();
    case 'next': return nextQuestion();
    case 'scores': if (G.phase === 'reveal') { G.phase = 'scores'; broadcast(); } return;
    case 'reset': return resetGame();
    case 'newcode': G.code = genCode(); return sendHost();
    case 'kick': {
      const p = G.players.get(String(m.pid));
      if (p) { G.players.delete(p.id); send(p.ws, { t: 'kicked' }); if (p.ws) p.ws.close(); broadcast(); }
      return;
    }
    default: return;
  }
}
function handlePlayer(ws, m) {
  const info = meta.get(ws);
  switch (m.t) {
    case 'join': {
      const name = String(m.name || '').trim().slice(0, 20);
      if (normCode(m.code) !== G.code) return send(ws, { t: 'rejected', reason: 'code' });
      if (!name) return send(ws, { t: 'rejected', reason: 'name' });
      if (G.players.size >= MAX_PLAYERS) return send(ws, { t: 'rejected', reason: 'full' });
      const p = { id: crypto.randomBytes(8).toString('hex'), name, pts: 0, last: 0, ws, answer: null };
      G.players.set(p.id, p);
      meta.set(ws, { role: 'player', pid: p.id });
      send(ws, { t: 'joined', pid: p.id, name });
      return broadcast();
    }
    case 'resume': {
      const p = G.players.get(String(m.pid));
      if (!p) return send(ws, { t: 'unknown' });
      if (p.ws && p.ws !== ws) { meta.delete(p.ws); try { p.ws.close(); } catch (e) { /* ignore */ } }
      p.ws = ws;
      meta.set(ws, { role: 'player', pid: p.id });
      send(ws, { t: 'joined', pid: p.id, name: p.name });
      return broadcast();
    }
    case 'answer': {
      const p = info && info.pid && G.players.get(info.pid);
      if (!p || G.phase !== 'question' || p.answer) return;
      const c = Number(m.c), q = G.deck[G.qIndex];
      if (!Number.isInteger(c) || c < 0 || c >= q.options.length) return;
      const ms = Date.now() - G.startedAt;
      if (ms > G.seconds * 1000 + 500) return;
      p.answer = { c, ms };
      sendPlayer(p); sendHost(); checkAllAnswered();
      return;
    }
    default: return;
  }
}

/* ---------- http ---------- */
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.json': 'application/json', '.png': 'image/png', '.svg': 'image/svg+xml', '.ico': 'image/x-icon' };
function sendFile(res, file) {
  fs.readFile(file, (err, buf) => {
    if (err) { res.writeHead(404, { 'Content-Type': 'text/plain' }); return res.end('Not found'); }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(file)] || 'application/octet-stream', 'Cache-Control': 'no-cache' });
    res.end(buf);
  });
}
const server = http.createServer((req, res) => {
  let p;
  try { p = decodeURIComponent(new URL(req.url, 'http://x').pathname); } catch (e) { res.writeHead(400); return res.end(); }
  if (p === '/health') { res.writeHead(200, { 'Content-Type': 'text/plain' }); return res.end('ok'); }
  if (p === '/host') { res.writeHead(302, { Location: '/host/' }); return res.end(); }
  let root = PUBLIC, rel = p;
  if (p.startsWith('/host/')) { root = HOSTDIR; rel = p.slice(5); }
  if (rel.endsWith('/')) rel += 'index.html';
  const file = path.normalize(path.join(root, rel));
  if (!file.startsWith(root + path.sep)) { res.writeHead(403); return res.end(); }
  sendFile(res, file);
});

const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 16384 });
wss.on('connection', (ws) => {
  ws.isAlive = true;
  ws.on('pong', () => { ws.isAlive = true; });
  let count = 0;
  const rate = setInterval(() => { count = 0; }, 1000);
  send(ws, { t: 'hello', now: Date.now() });
  ws.on('message', (data) => {
    if (++count > 30) { ws.close(); return; }
    let m;
    try { m = JSON.parse(data.toString()); } catch (e) { return; }
    if (!m || typeof m.t !== 'string') return;
    const info = meta.get(ws);
    if (m.t === 'host') {
      if (!safeEqual(m.key || '', HOST_KEY)) return send(ws, { t: 'badkey' });
      if (hostWs && hostWs !== ws) { send(hostWs, { t: 'replaced' }); try { hostWs.close(); } catch (e) { /* ignore */ } }
      hostWs = ws;
      meta.set(ws, { role: 'host' });
      send(ws, { t: 'hostok', cfg: { builtinCats: BUILTIN_CATS, tdbCats: TDB_CATS, bankSize: BANK.length } });
      return sendHost();
    }
    if (info && info.role === 'host') return handleHost(ws, m);
    return handlePlayer(ws, m);
  });
  ws.on('close', () => {
    clearInterval(rate);
    const info = meta.get(ws);
    if (info && info.role === 'host' && hostWs === ws) hostWs = null;
    if (info && info.role === 'player') {
      const p = G.players.get(info.pid);
      if (p && p.ws === ws) { p.ws = null; sendHost(); checkAllAnswered(); }
    }
  });
  ws.on('error', () => { /* ignore */ });
});
setInterval(() => {
  wss.clients.forEach((ws) => {
    if (ws.isAlive === false) return ws.terminate();
    ws.isAlive = false;
    try { ws.ping(); } catch (e) { /* ignore */ }
  });
}, 30000);

/* Self ping: keeps a free Render instance awake by calling its own public address.
 * Render sets RENDER_EXTERNAL_URL automatically. SELF_PING_URL overrides it. */
function startSelfPing() {
  const base = (process.env.SELF_PING_URL || process.env.RENDER_EXTERNAL_URL || '').trim().replace(/\/+$/, '');
  if (!base) return;
  const every = Number(process.env.SELF_PING_MS) || 10 * 60 * 1000; // Render sleeps after 15 idle minutes
  setInterval(() => {
    fetch(base + '/health').catch((e) => console.warn('[quiz] self ping failed:', e.message));
  }, every);
  console.log('[quiz] self ping on: ' + base + '/health every ' + Math.round(every / 60000 * 10) / 10 + ' min');
}

if (require.main === module) {
  server.listen(PORT, () => { console.log('[quiz] listening on port ' + PORT); startSelfPing(); });
}
module.exports = { mapOpenTdb, builtinQuestions, pickBuiltin };
