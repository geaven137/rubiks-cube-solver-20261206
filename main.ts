// A two-phase (Kociemba) 3x3x3 solver entry for the rubiks-cube-solver-01 bounty: for each instance it reads
// cube.txt and writes a short move string that solves it to solution.txt, in the half-turn metric, inside the
// bounty's wall budget.
//
// The algorithm is Herbert Kociemba's two-phase algorithm (public; https://kociemba.org/cube.htm). Phase 1 reaches
// the subgroup <U,D,R2,L2,F2,B2> with the (slice,twist) and (slice,flip) pruning tables; phase 2 solves the corner
// permutation, the UD-edge permutation and the slice permutation with their own tables. Phase-1 layers (0, 1, 2, ...
// moves to the subgroup) are enumerated in order and at every subgroup node a phase-2 search runs with the length
// bound left for it; the whole search is repeated with the bound lowered by one on every solution found, so the
// answer improves while the budget lasts. Every table is built at run time from the move definitions below, so the
// repository ships code only, and the search counts nodes instead of the clock, so two executions answer alike.
//
// The cubie model (corner and edge order, the six face turns, the facelet layout) follows the convention the bounty's
// kit, checker and generator share (generator/subject/cube.mjs, itself a port of cubejs 1.3.2, MIT).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const FACES = 'URFDLB';
const CORNER_COLOR = ['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];
const EDGE_COLOR = ['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U',9),f('R',1),f('F',3)], [f('U',7),f('F',1),f('L',3)], [f('U',1),f('L',1),f('B',3)], [f('U',3),f('B',1),f('R',3)],
  [f('D',3),f('F',9),f('R',7)], [f('D',1),f('L',9),f('F',7)], [f('D',7),f('B',9),f('L',7)], [f('D',9),f('R',9),f('B',7)],
];
const EDGE_FACELET = [
  [f('U',6),f('R',2)], [f('U',8),f('F',2)], [f('U',4),f('L',2)], [f('U',2),f('B',2)],
  [f('D',6),f('R',8)], [f('D',2),f('F',8)], [f('D',4),f('L',8)], [f('D',8),f('B',8)],
  [f('F',6),f('R',4)], [f('F',4),f('L',6)], [f('B',6),f('L',4)], [f('B',4),f('R',6)],
];
// The six face turns (cubejs's Cube.moves, U R F D L B): cp/co for the 8 corners, ep/eo for the 12 edges.
const BASIC = [
  { cp:[3,0,1,2,4,5,6,7], co:[0,0,0,0,0,0,0,0], ep:[3,0,1,2,4,5,6,7,8,9,10,11], eo:[0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp:[4,1,2,0,7,5,6,3], co:[2,0,0,1,1,0,0,2], ep:[8,1,2,3,11,5,6,7,4,9,10,0], eo:[0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp:[1,5,2,3,0,4,6,7], co:[1,2,0,0,2,1,0,0], ep:[0,9,2,3,4,8,6,7,1,5,10,11], eo:[0,1,0,0,0,1,0,0,1,1,0,0] },
  { cp:[0,1,2,3,5,6,7,4], co:[0,0,0,0,0,0,0,0], ep:[0,1,2,3,5,6,7,4,8,9,10,11], eo:[0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp:[0,2,6,3,4,1,5,7], co:[0,1,2,0,0,2,1,0], ep:[0,1,10,3,4,5,9,7,8,2,6,11], eo:[0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp:[0,1,3,7,4,5,2,6], co:[0,0,1,2,0,0,2,1], ep:[0,1,2,11,4,5,6,10,8,9,3,7], eo:[0,0,0,1,0,0,0,1,0,0,1,1] },
];
const NM = 18;
const PHASE2_MOVES = [0,1,2,9,10,11,4,7,13,16];

// ---- coordinate helpers ----
const FACT = [1,1,2,6,24,120,720,5040,40320];
const BIN = (() => { const t=[]; for(let n=0;n<13;n++){t.push([]);for(let k=0;k<13;k++){ if(k<0||k>n) t[n][k]=0; else { let r=1; for(let i=0;i<k;i++) r=r*(n-i)/(i+1); t[n][k]=Math.round(r);} } } return t; })();
const comb = (p) => BIN[p[3]][4]+BIN[p[2]][3]+BIN[p[1]][2]+BIN[p[0]][1];
const posFromComb = (s) => {
  let p3=11; while (BIN[p3][4] > s) p3--; s-=BIN[p3][4];
  let p2=p3-1; while (BIN[p2][3] > s) p2--; s-=BIN[p2][3];
  let p1=p2-1; while (BIN[p1][2] > s) p1--; s-=BIN[p1][2];
  let p0=p1-1; while (BIN[p0][1] > s) p0--; s-=BIN[p0][1];
  return [p0,p1,p2,p3];
};
const lehmer = (p) => { let idx=0; for(let i=0;i<p.length;i++){ let c=0; for(let j=i+1;j<p.length;j++) if(p[j]<p[i]) c++; idx+=c*FACT[p.length-1-i]; } return idx; };
const unlehmer = (idx,n) => { const p=new Array(n), free=[]; for(let i=0;i<n;i++) free.push(i);
  for(let i=0;i<n;i++){ const fa=FACT[n-1-i], c=Math.floor(idx/fa); idx-=c*fa; p[i]=free.splice(c,1)[0]; } return p; };

// ---- facelet parse ----
function cubiesFromFacelets(s){
  if (typeof s!=='string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i=0;i<6;i++) if (s[9*i+4]!==FACES[i]) return null;
  const cp=new Uint8Array(8), co=new Uint8Array(8), ep=new Uint8Array(12), eo=new Uint8Array(12);
  const seenC=new Set();
  for (let i=0;i<8;i++){
    let ori=0; while (ori<3 && s[CORNER_FACELET[i][ori]]!=='U' && s[CORNER_FACELET[i][ori]]!=='D') ori++;
    if (ori===3) return null;
    const c1=s[CORNER_FACELET[i][(ori+1)%3]], c2=s[CORNER_FACELET[i][(ori+2)%3]];
    const j=CORNER_COLOR.findIndex(cc=>cc[0]===s[CORNER_FACELET[i][ori]]&&cc[1]===c1&&cc[2]===c2);
    if (j<0||seenC.has(j)) return null; seenC.add(j); cp[i]=j; co[i]=ori;
  }
  const seenE=new Set();
  for (let i=0;i<12;i++){
    const a=s[EDGE_FACELET[i][0]], b=s[EDGE_FACELET[i][1]];
    let j=EDGE_COLOR.findIndex(ec=>ec[0]===a&&ec[1]===b), o=0;
    if (j<0){ j=EDGE_COLOR.findIndex(ec=>ec[0]===b&&ec[1]===a); o=1; }
    if (j<0||seenE.has(j)) return null; seenE.add(j); ep[i]=j; eo[i]=o;
  }
  return {cp,co,ep,eo};
}
// ---- coordinate encode/decode ----
const twistOf = (co) => { let t=0; for (let i=0;i<7;i++) t=3*t+co[i]; return t; };
const coFromTwist = (t) => { const co=new Uint8Array(8); let s=0; for (let i=6;i>=0;i--){ co[i]=t%3; t=(t-co[i])/3; s+=co[i]; } co[7]=(3-(s%3))%3; return co; };
const flipOf = (eo) => { let v=0; for (let i=0;i<11;i++) v=2*v+eo[i]; return v; };
const eoFromFlip = (v) => { const eo=new Uint8Array(12); let s=0; for (let i=10;i>=0;i--){ eo[i]=v%2; v=(v-eo[i])/2; s+=eo[i]; } eo[11]=(2-(s%2))%2; return eo; };
const SLICE_MAX = 494;
const sliceOf = (ep) => { const p=[]; for (let i=0;i<12;i++) if (ep[i]>=8) p.push(i); return SLICE_MAX-comb(p); };
const spOf = (ep) => lehmer([ep[8]-8,ep[9]-8,ep[10]-8,ep[11]-8]);
// canonical full-state from coordinates (unused coordinates solved)
const posFromSlice = (v) => posFromComb(SLICE_MAX - v);
function stateFrom(o){
  const cp = o.cp!==undefined ? Uint8Array.from(unlehmer(o.cp,8)) : Uint8Array.from([0,1,2,3,4,5,6,7]);
  const co = o.twist!==undefined ? coFromTwist(o.twist) : new Uint8Array(8);
  const ep = new Uint8Array(12);
  const ud = o.ep!==undefined ? unlehmer(o.ep,8) : [0,1,2,3,4,5,6,7];
  if (o.slice!==undefined || o.sp!==undefined){
    const pos = o.slice!==undefined ? posFromSlice(o.slice) : [8,9,10,11];
    const sl = o.sp!==undefined ? unlehmer(o.sp,4).map(x=>x+8) : [8,9,10,11];
    const isPos = new Uint8Array(12);
    for (const q of pos) isPos[q]=1;
    const rest=[]; for (let i=0;i<12;i++) if(!isPos[i]) rest.push(i);
    for (let k=0;k<4;k++) ep[pos[k]]=sl[k];
    for (let k=0;k<8;k++) ep[rest[k]]=ud[k];
  } else {
    for (let i=0;i<8;i++) ep[i]=ud[i];
    for (let i=0;i<4;i++) ep[8+i]=8+i;
  }
  const eo = o.flip!==undefined ? eoFromFlip(o.flip) : new Uint8Array(12);
  return {cp,co,ep,eo};
}
function applyMove(st, m){
  const face = BASIC[(m/3)|0], times = (m%3)+1;
  let {cp,co,ep,eo} = st;
  for (let k=0;k<times;k++){
    const ncp=new Uint8Array(8), nco=new Uint8Array(8), nep=new Uint8Array(12), neo=new Uint8Array(12);
    for (let to=0;to<8;to++){ const from=face.cp[to]; ncp[to]=cp[from]; nco[to]=(co[from]+face.co[to])%3; }
    for (let to=0;to<12;to++){ const from=face.ep[to]; nep[to]=ep[from]; neo[to]=(eo[from]+face.eo[to])%2; }
    cp=ncp; co=nco; ep=nep; eo=neo;
  }
  return {cp,co,ep,eo};
}
// ---- move tables ----
function buildTables(){
  const tMove=new Int16Array(NM*2187), fMove=new Int16Array(NM*2048), sMove=new Int16Array(NM*495);
  for (let v=0;v<2187;v++){ const st=stateFrom({twist:v}); for (let m=0;m<NM;m++) tMove[m*2187+v]=twistOf(applyMove(st,m).co); }
  for (let v=0;v<2048;v++){ const st=stateFrom({flip:v}); for (let m=0;m<NM;m++) fMove[m*2048+v]=flipOf(applyMove(st,m).eo); }
  for (let v=0;v<495;v++){ const st=stateFrom({slice:v}); for (let m=0;m<NM;m++) sMove[m*495+v]=sliceOf(applyMove(st,m).ep); }
  const cMove=new Int32Array(NM*40320), eMove=new Int32Array(NM*40320), pMove=new Int8Array(NM*24);
  for (let v=0;v<40320;v++){ const st=stateFrom({cp:v}); for (const m of PHASE2_MOVES) cMove[m*40320+v]=lehmer(applyMove(st,m).cp); }
  for (let v=0;v<40320;v++){ const st=stateFrom({ep:v}); for (const m of PHASE2_MOVES){ const e2=applyMove(st,m).ep; const a=new Uint8Array(8); for(let k=0;k<8;k++) a[k]=e2[k]; eMove[m*40320+v]=lehmer(a); } }
  for (let v=0;v<24;v++){ const st=stateFrom({sp:v}); for (const m of PHASE2_MOVES) pMove[m*24+v]=spOf(applyMove(st,m).ep); }
  return {tMove,fMove,sMove,cMove,eMove,pMove};
}
// ---- prune tables (BFS) ----
function bfsProduct(sizeA,sizeB,transA,transB,moves){
  const d=new Uint8Array(sizeA*sizeB).fill(255); d[0]=0;
  let q=new Int32Array(sizeA*sizeB), head=0, tail=0; q[tail++]=0;
  while (head<tail){
    const cur=q[head++]; const dep=d[cur];
    const a=Math.floor(cur/sizeB), b=cur-a*sizeB;
    for (let i=0;i<moves.length;i++){ const m=moves[i];
      const na=transA[m*sizeA+a], nb=transB[m*sizeB+b]; const nx=na*sizeB+nb;
      if (d[nx]===255){ d[nx]=dep+1; q[tail++]=nx; }
    }
  }
  return d;
}
function bfsSingle(size,trans,moves){
  const d=new Uint8Array(size).fill(255); d[0]=0;
  let q=new Int32Array(size), head=0,tail=0; q[tail++]=0;
  while (head<tail){ const cur=q[head++]; const dep=d[cur];
    for (let i=0;i<moves.length;i++){ const nx=trans[moves[i]*size+cur]; if (d[nx]===255){ d[nx]=dep+1; q[tail++]=nx; } } }
  return d;
}

// ---- solver ----
const ALL_MOVES = Array.from({length:18},(_,i)=>i);
const MAXD = 40;
function makeSolver(T, opts){
  const {tMove,fMove,sMove,cMove,eMove,pMove}=T;
  const P1a = bfsProduct(495,2048,sMove,fMove,ALL_MOVES);
  const P1b = bfsProduct(495,2187,sMove,tMove,ALL_MOVES);
  const cpR = bfsSingle(40320,cMove,PHASE2_MOVES);
  const epR = bfsSingle(40320,eMove,PHASE2_MOVES);
  const spR = bfsSingle(24,pMove,PHASE2_MOVES);
  const cpSpR = bfsProduct(40320,24,cMove,pMove,PHASE2_MOVES);
  const epSpR = bfsProduct(40320,24,eMove,pMove,PHASE2_MOVES);

  const p1Arr=new Int8Array(MAXD), p2Arr=new Int8Array(MAXD);
  const cpStack=new Uint8Array(MAXD*8), epStack=new Uint8Array(MAXD*12);
  let nodes=0, nodeLimit=0, best=null, bestLen=0, p2cap=12, cap1=0, n1=0, n2=0, p2calls=0;

  function search2(cp,ep,sp,depth,lastFace,limit){
    nodes++; n2++;
    if (nodes>nodeLimit) return -1;
    let h=cpR[cp]; const v2=epR[ep]; if(v2>h)h=v2; const v3=spR[sp]; if(v3>h)h=v3;
    const v4=cpSpR[cp*24+sp]; if(v4>h)h=v4; const v5=epSpR[ep*24+sp]; if(v5>h)h=v5;
    if (depth+h>limit) return -1;
    if (cp===0&&ep===0&&sp===0) return depth;
    if (depth>=limit) return -1;
    for (let i=0;i<10;i++){
      const m=PHASE2_MOVES[i], face=(m/3)|0;
      if (face===lastFace) continue;
      p2Arr[depth]=m;
      const r=search2(cMove[m*40320+cp],eMove[m*40320+ep],pMove[m*24+sp],depth+1,face,limit);
      if (r>=0) return r;
      if (nodes>nodeLimit) return -1;
    }
    return -1;
  }
  function phase2Opt(cp,ep,sp,maxLim){
    let h=cpR[cp]; const v2=epR[ep]; if(v2>h)h=v2; const v3=spR[sp]; if(v3>h)h=v3;
    const v4=cpSpR[cp*24+sp]; if(v4>h)h=v4; const v5=epSpR[ep*24+sp]; if(v5>h)h=v5;
    if (h===0 && cp===0 && ep===0 && sp===0) return 0;
    for (let lim=h; lim<=maxLim; lim++){
      const d2=search2(cp,ep,sp,0,-1,lim);
      if (d2>=0) return d2;
      if (nodes>nodeLimit) return -1;
    }
    return -1;
  }
  function search1(t,f,s,depth,lastFace,maxD1){
    nodes++; n1++;
    if (nodes>nodeLimit) return false;
    let h=P1a[s*2048+f]; const hb=P1b[s*2187+t]; if(hb>h)h=hb;
    if (depth+h>maxD1) return false;
    const cpNow=lehmer(ArraysFrom(cpStack,depth*8,8));
    if (depth+cpR[cpNow]>bound) return false;
    if (t===0&&f===0&&s===0){
      if (depth<=bound){
        const o=depth*8, oe=depth*12;
        const cp=lehmer(ArraysFrom(cpStack,o,8));
        const ep=lehmer(ArraysFrom(epStack,oe,8));
        const sp=lehmer([epStack[oe+8]-8,epStack[oe+9]-8,epStack[oe+10]-8,epStack[oe+11]-8]);
        let lim=bound-depth; if (lim>p2cap) lim=p2cap;
        if (lim>=0){
          p2calls++; const d2=search2(cp,ep,sp,0,-1,lim);
          if (d2>=0){
            bestLen=depth+d2;
            p1Base=depth; p2Len=d2;
            best=1;
            bestMoves=new Int8Array(depth+d2);
            for (let i=0;i<depth;i++) bestMoves[i]=p1Arr[i];
            for (let i=0;i<d2;i++) bestMoves[depth+i]=p2Arr[i];
            if (stopOnFind) return true;
            if (firstLen===0){ firstLen=bestLen; firstNodes=nodes; }
            bound=bestLen-1;
          }
          if (nodes>nodeLimit) return false;
        }
      }
    }
    if (depth===maxD1) return false;
    const o=depth*8, oe=depth*12, o2=(depth+1)*8, o2e=(depth+1)*12;
    for (let m=0;m<18;m++){
      const face=(m/3)|0;
      if (face===lastFace) continue;
      const times=(m%3)+1, fc=BASIC[face];
      if (times===1){
        for (let k=0;k<8;k++) cpStack[o2+k]=cpStack[o+fc.cp[k]];
        for (let k=0;k<12;k++) epStack[o2e+k]=epStack[oe+fc.ep[k]];
      } else if (times===2){
        for (let k=0;k<8;k++) cpStack[o2+k]=cpStack[o+fc.cp[fc.cp[k]]];
        for (let k=0;k<12;k++) epStack[o2e+k]=epStack[oe+fc.ep[fc.ep[k]]];
      } else {
        for (let k=0;k<8;k++) cpStack[o2+k]=cpStack[o+fc.cp[fc.cp[fc.cp[k]]]];
        for (let k=0;k<12;k++) epStack[o2e+k]=epStack[oe+fc.ep[fc.ep[fc.ep[k]]]];
      }
      p1Arr[depth]=m;
      const nt=tMove[m*2187+t], nf=fMove[m*2048+f], ns=sMove[m*495+s];
      if (search1(nt,nf,ns,depth+1,face,maxD1)) return true;
      if (nodes>nodeLimit) return false;
    }
    return false;
  }
  var p1Base=0, p2Len=0, bestMoves=null, bound=0, stopOnFind=true, firstLen=0, firstNodes=0;
  function searchOnce(t0,f0,s0,target){
    bound=target; p2cap=opts.p2cap2; stopOnFind=true; best=null; bestMoves=null;
    for (let d1=0; d1<=opts.d1max2; d1++){
      if (search1(t0,f0,s0,0,-1,d1)) return bestMoves === null ? null : Array.from(bestMoves);
      if (nodes>nodeLimit) return null;
    }
    return null;
  }
  function solve(st, info, budget){
    const t0=twistOf(st.co), f0=flipOf(st.eo), s0=sliceOf(st.ep);
    const cp0=lehmer(st.cp), ep0=lehmer(ArraysFrom(st.ep,0,8)), sp0=spOf(st.ep);
    let LB=P1a[s0*2048+f0]; const b=P1b[s0*2187+t0]; if(b>LB)LB=b;
    if(cpR[cp0]>LB)LB=cpR[cp0]; if(epR[ep0]>LB)LB=epR[ep0];
    if(cpSpR[cp0*24+sp0]>LB)LB=cpSpR[cp0*24+sp0]; if(epSpR[ep0*24+sp0]>LB)LB=epSpR[ep0*24+sp0];
    for (let k=0;k<8;k++) cpStack[k]=st.cp[k];
    for (let k=0;k<12;k++) epStack[k]=st.ep[k];
    nodes=0; nodeLimit=budget;
    let moves=null;
    for (let target=opts.maxTotal; target>=LB; target--){
      const got=searchOnce(t0,f0,s0,target);
      if (got===null) break;
      moves=got;
      if (nodes>nodeLimit) break;
    }
    if (info){ info.nodes=nodes; info.lb=LB; }
    return moves;
  }
  return { solve, get nodes(){return nodes;}, get n1(){return n1;}, get n2(){return n2;}, get p2calls(){return p2calls;} };
}
function ArraysFrom(buf,off,n){ const a=new Uint8Array(n); for(let k=0;k<n;k++) a[k]=buf[off+k]; return a; }

// ---- the run: one wall across the set, budgeted by work ----
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const MOVE_NAMES = ['U', 'R', 'F', 'D', 'L', 'B'];
const moveName = (m) => MOVE_NAMES[(m / 3) | 0] + ['', '2', "'"][m % 3];
/** Node budget for one instance: fixed, so an answer never depends on how fast the machine is or when it runs. */
const NODES_PER_CUBE = 7000000;

const tables = buildTables();
const solver = makeSolver(tables, { maxTotal: 22, p2cap2: 12, d1max2: 12 });
for (const id of readdirSync(IN).sort()) {
  let text = '\n';
  try {
    const state = cubiesFromFacelets(readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim());
    if (state !== null) {
      const moves = solver.solve(state, {}, NODES_PER_CUBE);
      if (moves !== null && moves.length > 0) text = moves.map(moveName).join(' ') + '\n';
    }
  } catch (e) {
    text = '\n';
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), text);
}
