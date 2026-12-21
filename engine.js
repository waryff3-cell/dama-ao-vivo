/* Motor de dama (regras brasileiras).
   Tabuleiro 8x8, índice = linha*8+coluna, linha 0 = lado do adversário (topo).
   1 = minha pedra, 2 = minha dama, -1 = pedra adversária, -2 = dama adversária.
   Eu (1) ando para cima (linha diminui). Captura obrigatória, lei da maioria,
   pedra captura para trás, dama voa.
   Carregado pela página (regras) e como Web Worker (busca do melhor lance). */
var PAR = 1;
function setPar(p) { PAR = p; }
function isDark(i) { return (((i >> 3) + (i & 7)) & 1) === PAR; }
var DIRS = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
function inB(r, c) { return r >= 0 && r < 8 && c >= 0 && c < 8; }

function initial() {
  var b = new Int8Array(64);
  for (var i = 0; i < 64; i++) {
    if (!isDark(i)) continue;
    var r = i >> 3;
    if (r < 3) b[i] = -1; else if (r > 4) b[i] = 1;
  }
  return b;
}

function capSearch(b, s, king, from, path, capd, out) {
  var r = from >> 3, c = from & 7, found = false;
  for (var d = 0; d < 4; d++) {
    var dr = DIRS[d][0], dc = DIRS[d][1], rr = r + dr, cc = c + dc;
    if (king) while (inB(rr, cc) && !b[rr * 8 + cc]) { rr += dr; cc += dc; }
    if (!inB(rr, cc)) continue;
    var j = rr * 8 + cc;
    if (b[j] * s >= 0 || capd.indexOf(j) >= 0) continue;
    var lr = rr + dr, lc = cc + dc;
    while (inB(lr, lc) && !b[lr * 8 + lc]) {
      var l = lr * 8 + lc;
      found = true;
      capSearch(b, s, king, l, path.concat(l), capd.concat(j), out);
      if (!king) break;
      lr += dr; lc += dc;
    }
  }
  if (!found && capd.length) out.push({ path: path, caps: capd });
}

function genMoves(b, s) {
  var caps = [], i, p;
  for (i = 0; i < 64; i++) {
    p = b[i];
    if (p * s <= 0) continue;
    b[i] = 0;
    capSearch(b, s, Math.abs(p) === 2, i, [i], [], caps);
    b[i] = p;
  }
  if (caps.length) {
    var mx = 0;
    caps.forEach(function (m) { mx = Math.max(mx, m.caps.length); });
    return caps.filter(function (m) { return m.caps.length === mx; });
  }
  var mv = [];
  for (i = 0; i < 64; i++) {
    p = b[i];
    if (p * s <= 0) continue;
    var r = i >> 3, c = i & 7;
    if (Math.abs(p) === 1) {
      for (var k = -1; k <= 1; k += 2) {
        var rr = r - s, cc = c + k;
        if (inB(rr, cc) && !b[rr * 8 + cc]) mv.push({ path: [i, rr * 8 + cc], caps: [] });
      }
    } else {
      for (var d = 0; d < 4; d++) {
        var dr = DIRS[d][0], dc = DIRS[d][1], r2 = r + dr, c2 = c + dc;
        while (inB(r2, c2) && !b[r2 * 8 + c2]) { mv.push({ path: [i, r2 * 8 + c2], caps: [] }); r2 += dr; c2 += dc; }
      }
    }
  }
  return mv;
}

function apply(b, m) {
  var nb = b.slice(), from = m.path[0], to = m.path[m.path.length - 1], p = nb[from];
  nb[from] = 0;
  m.caps.forEach(function (x) { nb[x] = 0; });
  if (p === 1 && (to >> 3) === 0) p = 2;
  if (p === -1 && (to >> 3) === 7) p = -2;
  nb[to] = p;
  return nb;
}

function evaluate(b, s) {
  var sc = 0;
  for (var i = 0; i < 64; i++) {
    var p = b[i];
    if (!p) continue;
    var r = i >> 3, c = i & 7, v;
    if (p === 1) v = 100 + (7 - r) * 4 + (r === 7 ? 8 : 0);
    else if (p === -1) v = -(100 + r * 4 + (r === 0 ? 8 : 0));
    else v = p > 0 ? 330 : -330;
    if (c > 1 && c < 6 && r > 1 && r < 6) v += p > 0 ? 4 : -4;
    sc += v;
  }
  return sc * s;
}

var nodes = 0, deadline = 0, stop = false;
function negamax(b, s, d, a, beta, ply) {
  if ((++nodes & 1023) === 0 && Date.now() > deadline) stop = true;
  if (stop) return 0;
  var ms = genMoves(b, s);
  if (!ms.length) return -100000 + ply;
  if (ply > 48 || (d <= 0 && !ms[0].caps.length)) return evaluate(b, s);
  var best = -Infinity;
  for (var k = 0; k < ms.length; k++) {
    var v = -negamax(apply(b, ms[k]), -s, d - 1, -beta, -a, ply + 1);
    if (stop) return 0;
    if (v > best) best = v;
    if (v > a) a = v;
    if (a >= beta) break;
  }
  return best;
}

function think(b, s, ms) {
  var moves = genMoves(b, s);
  if (!moves.length) return null;
  if (moves.length === 1) return { move: moves[0], score: 0, depth: 0, forced: true };
  deadline = Date.now() + ms; stop = false; nodes = 0;
  var bestMove = moves[0], bestScore = 0, depth = 0;
  for (var d = 1; d <= 40; d++) {
    var a = -Infinity, bm = null, bs = -Infinity;
    var ord = [bestMove].concat(moves.filter(function (x) { return x !== bestMove; }));
    for (var k = 0; k < ord.length; k++) {
      var v = -negamax(apply(b, ord[k]), -s, d - 1, -Infinity, -a, 1);
      if (stop) break;
      if (v > bs) { bs = v; bm = ord[k]; }
      if (v > a) a = v;
    }
    if (stop) break;
    bestMove = bm; bestScore = bs; depth = d;
    if (Math.abs(bs) > 90000) break;
  }
  return { move: bestMove, score: bestScore, depth: depth };
}

/* Quando roda como Worker: recebe {id, board, side, ms} e devolve o resultado. */
if (typeof document === 'undefined' && typeof self !== 'undefined' && typeof postMessage === 'function') {
  self.onmessage = function (e) {
    var q = e.data;
    var r = think(Int8Array.from(q.board), q.side, q.ms);
    postMessage({ id: q.id, result: r });
  };
}
