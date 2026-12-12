{
'use strict';
const $=s=>document.querySelector(s), $$=s=>[...document.querySelectorAll(s)];
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fmt=(v,d=4)=>{ if(v===undefined||v===null||Number.isNaN(v)) return '—'; if(!isFinite(v)) return v>0?'∞':'−∞'; const a=Math.abs(v); if(a!==0&&(a<1e-3||a>=1e5)) return v.toExponential(2).replace('-','−'); return String(+v.toPrecision(d)).replace('-','−'); };
const vec=x=>{const sc=1e-11*(1+Math.max(...Array.from(x,Math.abs)));const c=Array.from(x,v=>Math.abs(v)<sc?0:v);return c.length===1?fmt(c[0]):'('+c.map(v=>fmt(v)).join(', ')+')';};
const cplx=r=>r?(Math.abs(r.im)<1e-9?fmt(r.re):`${fmt(r.re)} ± ${fmt(Math.abs(r.im))}i`):'—';
function lcg(seed){let s=seed>>>0;return()=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s/4294967296;};}
const H=x=>x>=0?1:0;

/* ---------- expression parser ---------- */
const FN={sin:'Math.sin',cos:'Math.cos',tan:'Math.tan',exp:'Math.exp',log:'Math.log',ln:'Math.log',log10:'Math.log10',sqrt:'Math.sqrt',abs:'Math.abs',tanh:'Math.tanh',sinh:'Math.sinh',cosh:'Math.cosh',atan:'Math.atan',asin:'Math.asin',acos:'Math.acos',atan2:'Math.atan2',min:'Math.min',max:'Math.max',pow:'Math.pow',sign:'Math.sign',floor:'Math.floor',H:'_H',heav:'_H'};
const CONST={pi:'Math.PI',e:'Math.E'};
function lex(src){
  const toks=[],re=/\s*(?:((?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)|([A-Za-z_]\w*)|(\*\*|[-+*/^(),]))/y;
  re.lastIndex=0;
  while(re.lastIndex<src.length){
    const at=re.lastIndex;
    if(/^\s*$/.test(src.slice(at))) break;
    const m=re.exec(src);
    if(!m) throw new Error(`unexpected character "${src.slice(at).trim()[0]}"`);
    const txt=m[1]??m[2]??m[3], s=re.lastIndex-txt.length;
    toks.push(m[1]!==undefined?{t:'n',v:m[1],s,e:re.lastIndex}:m[2]!==undefined?{t:'i',v:m[2],s,e:re.lastIndex}:{t:'o',v:m[3]==='**'?'^':m[3],s,e:re.lastIndex});
  }
  return toks;
}
function parse(src){
  const T=lex(src);let p=0;
  const isOp=v=>T[p]&&T[p].t==='o'&&T[p].v===v;
  const eat=v=>{if(!isOp(v)) throw new Error(`expected "${v}"`+(T[p]?` but found "${T[p].v}"`:' at the end'));p++;};
  function E(){let a=Mu();while(isOp('+')||isOp('-')){const o=T[p++].v;a={k:'b',o,a,b:Mu()};}return a;}
  function Mu(){let a=U();while(isOp('*')||isOp('/')){const o=T[p++].v;a={k:'b',o,a,b:U()};}return a;}
  function U(){if(isOp('-')){p++;return{k:'neg',a:U()};}if(isOp('+')){p++;return U();}return Pw();}
  function Pw(){const a=Pr();if(isOp('^')){p++;return{k:'b',o:'^',a,b:U()};}return a;}
  function Pr(){
    const t=T[p++];
    if(!t) throw new Error('the expression ends too early');
    if(t.t==='n') return{k:'n',v:+t.v};
    if(t.t==='i'){
      if(isOp('(')){p++;const args=[],srcs=[];
        if(isOp(')')) p++;
        else for(;;){const st=p;args.push(E());srcs.push(src.slice(T[st].s,T[p-1].e));if(isOp(',')){p++;continue;}eat(')');break;}
        return{k:'c',n:t.v,args,srcs};}
      return{k:'id',n:t.v};
    }
    if(t.v==='('){const a=E();eat(')');return a;}
    throw new Error(`unexpected "${t.v}"`);
  }
  const ast=E();
  if(p<T.length) throw new Error(`unexpected "${T[p].v}" (write multiplication explicitly, e.g. 2*x)`);
  return ast;
}
function gen(nd,cx){
  switch(nd.k){
    case 'n': return String(nd.v);
    case 'neg': return `(-${gen(nd.a,cx)})`;
    case 'b': {const a=gen(nd.a,cx),b=gen(nd.b,cx);return nd.o==='^'?`Math.pow(${a},${b})`:`(${a}${nd.o}${b})`;}
    case 'id': return cx.id(nd.n);
    case 'c': return cx.call(nd);
  }
}
const fnCall=(cx)=>nd=>{if(!FN[nd.n]) throw new Error(`unknown function "${nd.n}"`);return `${FN[nd.n]}(${nd.args.map(a=>gen(a,cx)).join(',')})`;};
const lines=s=>s.split('\n').map((l,i)=>({l:l.replace(/#.*$/,'').trim(),i:i+1})).filter(o=>o.l);
const RESERVED=new Set(['t',...Object.keys(FN),...Object.keys(CONST)]);

function buildModel(eqSrc,parSrc,histSrc){
  const eqs=[];
  for(const {l,i} of lines(eqSrc)){
    const m=l.match(/^(?:d\s*([A-Za-z_]\w*)\s*\/\s*dt|([A-Za-z_]\w*)\s*')\s*=\s*(.+)$/);
    if(!m) throw new Error(`Equations, line ${i}: write it as  x' = expression`);
    eqs.push({v:m[1]||m[2],rhs:m[3],i});
  }
  if(!eqs.length) throw new Error("Write at least one equation, e.g.  x' = -x(t-tau)");
  const vars=eqs.map(e=>e.v);
  vars.forEach((v,k)=>{ if(RESERVED.has(v)) throw new Error(`"${v}" is reserved; choose another variable name`); if(vars.indexOf(v)!==k) throw new Error(`Two equations define ${v}'`); });
  const params=[],pv=[],pr=[];
  for(const {l,i} of lines(parSrc)){
    const m=l.match(/^([A-Za-z_]\w*)\s*=\s*([^\[]+?)\s*(?:\[\s*([^,\]]+?)\s*,\s*([^\]]+?)\s*\])?$/);
    if(!m) throw new Error(`Parameters, line ${i}: write it as  name = value  or  name = value [min, max]`);
    const n=m[1];
    if(RESERVED.has(n)||vars.includes(n)) throw new Error(`Parameters, line ${i}: "${n}" is already used as a variable or built-in name`);
    if(params.includes(n)) throw new Error(`Parameters, line ${i}: "${n}" is defined twice`);
    const ev=s=>{const cx={id:x=>{if(CONST[x]) return CONST[x];const j=params.indexOf(x);if(j>=0) return String(pv[j]);throw new Error(`unknown symbol "${x}"`);},call:null};cx.call=fnCall(cx);const v=new Function('_H','return '+gen(parse(s),cx))(H);if(!isFinite(v)) throw new Error('value is not a finite number');return v;};
    let v,lo,hi;
    try{v=ev(m[2]);if(m[3]!==undefined){lo=ev(m[3]);hi=ev(m[4]);}}catch(e){throw new Error(`Parameters, line ${i}: ${e.message}`);}
    if(lo===undefined){ if(v>0){lo=0;hi=2.5*v;} else if(v<0){lo=2.5*v;hi=-2.5*v;} else {lo=-1;hi=1;} }
    if(!(hi>lo)) throw new Error(`Parameters, line ${i}: the range must have min < max`);
    params.push(n);pv.push(v);pr.push([lo,hi]);
  }
  const groups=[],refs=[];let usesT=false;
  const pIdx=n=>params.indexOf(n);
  const dcx={id:n=>{if(n==='t') return 't';if(CONST[n]) return CONST[n];const j=pIdx(n);if(j>=0) return `P[${j}]`;if(vars.includes(n)) throw new Error(`state-dependent delays (${n} inside a delay) are not supported`);throw new Error(`unknown symbol "${n}" (declare it under Parameters)`);},call:null};
  dcx.call=fnCall(dcx);
  const rcx={id:n=>{const v=vars.indexOf(n);if(v>=0) return `X[${v}]`;if(n==='t'){usesT=true;return 't';}if(CONST[n]) return CONST[n];const j=pIdx(n);if(j>=0) return `P[${j}]`;throw new Error(`unknown symbol "${n}" (declare it under Parameters)`);},
    call:nd=>{const v=vars.indexOf(nd.n);
      if(v<0) return fnCall(rcx)(nd);
      if(nd.args.length!==1) throw new Error(`write a delayed value as ${nd.n}(t - delay)`);
      const code=gen(nd.args[0],dcx);
      if(code==='t') return `X[${v}]`;
      let g=groups.findIndex(G=>G.code===code);
      if(g<0){
        const fn=new Function('_H',`return function(t,P){return ${code}}`)(H);
        const txt=nd.srcs[0].replace(/\s+/g,''), mm=txt.match(/^t-(.+)$/);
        g=groups.length;groups.push({code,fn,label:mm?mm[1]:`t−(${txt})`,tau:P=>-fn(0,P)});
      }
      let r=refs.findIndex(R=>R.v===v&&R.g===g);
      if(r<0){r=refs.length;refs.push({v,g});}
      return `D[${r}]`;}};
  const body=eqs.map((e,k)=>{try{return `out[${k}]=${gen(parse(e.rhs),rcx)};`;}catch(err){throw new Error(`Equation for ${e.v}' (line ${e.i}): ${err.message}`);}}).join('\n');
  const f=new Function('_H',`return function(t,X,D,P,out){${body}}`)(H);
  for(const G of groups){
    const a=G.fn(0,pv),b=G.fn(1,pv),c=G.fn(2.5,pv);
    if(Math.abs(b-a-1)>1e-9||Math.abs(c-a-2.5)>1e-9) throw new Error(`The delayed argument "${G.label}" must have the form t − (constant delay)`);
    if(-a< -1e-12) throw new Error(`"${G.label}" points to the future (an advanced argument); only delays are supported`);
  }
  const hist=vars.map(()=>null);
  const hcx={id:n=>{if(n==='t') return 't';if(CONST[n]) return CONST[n];const j=pIdx(n);if(j>=0) return `P[${j}]`;throw new Error(`unknown symbol "${n}"`);},call:null};hcx.call=fnCall(hcx);
  for(const {l,i} of lines(histSrc)){
    const m=l.match(/^([A-Za-z_]\w*)\s*(?:\(\s*t\s*\))?\s*=\s*(.+)$/);
    if(!m) throw new Error(`History, line ${i}: write it as  x = expression in t`);
    const v=vars.indexOf(m[1]);
    if(v<0) throw new Error(`History, line ${i}: "${m[1]}" is not a state variable`);
    try{hist[v]=new Function('_H',`return function(t,P){return ${gen(parse(m[2]),hcx)}}`)(H);}catch(e){throw new Error(`History, line ${i}: ${e.message}`);}
  }
  const defHist=hist.map(h=>!h);
  for(let v=0;v<hist.length;v++) if(!hist[v]) hist[v]=()=>0.1;
  const isDelay=params.map((_,j)=>groups.some(G=>G.code.includes(`P[${j}]`)));
  return {vars,n:vars.length,params,pv,pr,groups,refs,f,hist,defHist,usesT,isDelay};
}

/* ---------- DDE solver: RK4 + Hermite interpolation, ring buffer ---------- */
class DDE{
  constructor(M,P,h,histFn){
    this.M=M;this.n=M.n;this.P=P;
    const tau=this.tau=M.groups.map(g=>g.tau(P));
    let tmax=0,tmin=Infinity;
    for(const t of tau){if(!(t>=-1e-12)) throw new Error('Delays must be non-negative; check the delay parameters');if(t>tmax)tmax=t;if(t>1e-12&&t<tmin)tmin=t;}
    if(!(h>0)) throw new Error('Step h must be positive');
    if(tmin<Infinity&&h>tmin) h=tmin;
    this.h=h;this.tmax=tmax;this.L=Math.ceil(tmax/h)+3;
    const n=this.n;
    this.X=new Float64Array(this.L*n);this.F=new Float64Array(this.L*n);
    this.k=0;this.t=0;this.hist=histFn;this.bad=false;
    this.x=new Float64Array(n);for(let i=0;i<n;i++) this.x[i]=histFn(0,i);
    this.tmp();
  }
  tmp(){const n=this.n;this.D=new Float64Array(this.M.refs.length);this.k1=new Float64Array(n);this.k2=new Float64Array(n);this.k3=new Float64Array(n);this.k4=new Float64Array(n);this.xs=new Float64Array(n);}
  val(s,i){
    if(s<=0) return this.hist(s,i);
    const h=this.h,n=this.n,L=this.L,u=s/h;let j=Math.floor(u);
    if(j>=this.k){const b=(this.k%L)*n+i;return this.X[b]+(s-this.k*h)*this.F[b];}
    if(j<this.k-L+1) j=this.k-L+1;
    const th=u-j,b0=(j%L)*n+i,b1=((j+1)%L)*n+i;
    const y0=this.X[b0],y1=this.X[b1],f0=this.F[b0]*h,f1=this.F[b1]*h,t2=th*th,t3=t2*th;
    return (2*t3-3*t2+1)*y0+(t3-2*t2+th)*f0+(3*t2-2*t3)*y1+(t3-t2)*f1;
  }
  dfill(ts,xs){const R=this.M.refs,D=this.D,tau=this.tau;for(let r=0;r<R.length;r++){const tt=tau[R[r].g];D[r]=tt<1e-12?xs[R[r].v]:this.val(ts-tt,R[r].v);}}
  step(){
    const n=this.n,h=this.h,x=this.x,P=this.P,f=this.M.f,t=this.t,k1=this.k1,k2=this.k2,k3=this.k3,k4=this.k4,xs=this.xs,D=this.D;
    this.dfill(t,x);f(t,x,D,P,k1);
    const b=(this.k%this.L)*n;
    for(let i=0;i<n;i++){this.X[b+i]=x[i];this.F[b+i]=k1[i];}
    for(let i=0;i<n;i++) xs[i]=x[i]+0.5*h*k1[i];
    this.dfill(t+0.5*h,xs);f(t+0.5*h,xs,D,P,k2);
    for(let i=0;i<n;i++) xs[i]=x[i]+0.5*h*k2[i];
    this.dfill(t+0.5*h,xs);f(t+0.5*h,xs,D,P,k3);
    for(let i=0;i<n;i++) xs[i]=x[i]+h*k3[i];
    this.dfill(t+h,xs);f(t+h,xs,D,P,k4);
    let ok=true;
    for(let i=0;i<n;i++){x[i]+=h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);if(!(Math.abs(x[i])<1e10)) ok=false;}
    this.k++;this.t=this.k*h;if(!ok) this.bad=true;
  }
  clone(){const c=Object.create(DDE.prototype);Object.assign(c,this);c.X=this.X.slice();c.F=this.F.slice();c.x=this.x.slice();c.tmp();return c;}
  snapshot(){
    const n=this.n,L=this.L,cnt=Math.min(this.k,L-2)+1;
    const X=new Float64Array(cnt*n),F=new Float64Array(cnt*n),f0=new Float64Array(n);
    this.dfill(this.t,this.x);this.M.f(this.t,this.x,this.D,this.P,f0);
    for(let i=0;i<n;i++){X[i]=this.x[i];F[i]=f0[i];}
    for(let m=1;m<cnt;m++){const b=((this.k-m)%L)*n;for(let i=0;i<n;i++){X[m*n+i]=this.X[b+i];F[m*n+i]=this.F[b+i];}}
    return {h:this.h,n,cnt,X,F};
  }
}
const modelHist=(M,P)=>(s,i)=>M.hist[i](s,P);
function snapHist(sn){
  const {h,n,cnt,X,F}=sn;
  return (s,i)=>{
    const u=-s/h;let m=Math.floor(u);
    if(m>=cnt-1) return X[(cnt-1)*n+i];
    if(m<0) m=0;
    const th=1-(u-m),y0=X[(m+1)*n+i],y1=X[m*n+i],f0=F[(m+1)*n+i]*h,f1=F[m*n+i]*h,t2=th*th,t3=t2*th;
    return (2*t3-3*t2+1)*y0+(t3-2*t2+th)*f0+(3*t2-2*t3)*y1+(t3-t2)*f1;
  };
}

/* ---------- linear algebra ---------- */
function solveLin(A,b){
  const n=b.length,M=A.map(r=>Array.from(r)),x=Array.from(b);
  for(let c=0;c<n;c++){
    let p=c;for(let r=c+1;r<n;r++) if(Math.abs(M[r][c])>Math.abs(M[p][c])) p=r;
    if(!(Math.abs(M[p][c])>1e-300)) return null;
    [M[c],M[p]]=[M[p],M[c]];[x[c],x[p]]=[x[p],x[c]];
    for(let r=c+1;r<n;r++){const f=M[r][c]/M[c][c];if(f){for(let k=c;k<n;k++) M[r][k]-=f*M[c][k];x[r]-=f*x[c];}}
  }
  for(let c=n-1;c>=0;c--){let s=x[c];for(let k=c+1;k<n;k++) s-=M[c][k]*x[k];x[c]=s/M[c][c];}
  return x;
}
/* ---------- eigenvalues of a real matrix ----------
   Balancing, Householder reduction to upper Hessenberg form, then the
   Francis implicit double-shift QR iteration (Golub & Van Loan,
   Matrix Computations, 4th ed., Algorithms 7.4.2 and 7.5.1–7.5.2). */
function balanceM(H,n){
  for(let sweep=0,done=false;sweep<100&&!done;sweep++){
    done=true;
    for(let i=0;i<n;i++){
      let c=0,r=0;
      for(let j=0;j<n;j++) if(j!==i){c+=Math.abs(H[j][i]);r+=Math.abs(H[i][j]);}
      if(c===0||r===0) continue;
      const f=2**Math.round(Math.log2(Math.sqrt(r/c)));
      if(f!==1&&c*f+r/f<0.95*(c+r)){done=false;for(let j=0;j<n;j++){H[i][j]/=f;H[j][i]*=f;}}
    }
  }
}
function toHessenberg(H,n){
  const v=new Float64Array(n);
  for(let k=0;k<n-2;k++){
    let s=0;for(let i=k+1;i<n;i++) s+=H[i][k]*H[i][k];
    const nx=Math.sqrt(s);if(nx===0) continue;
    for(let i=k+1;i<n;i++) v[i]=H[i][k];
    v[k+1]-=H[k+1][k]>0?-nx:nx;
    let vn=0;for(let i=k+1;i<n;i++) vn+=v[i]*v[i];
    if(vn===0) continue;
    const b=2/vn;
    for(let j=k;j<n;j++){let t=0;for(let i=k+1;i<n;i++) t+=v[i]*H[i][j];t*=b;for(let i=k+1;i<n;i++) H[i][j]-=t*v[i];}
    for(let i=0;i<n;i++){let t=0;for(let j=k+1;j<n;j++) t+=H[i][j]*v[j];t*=b;for(let j=k+1;j<n;j++) H[i][j]-=t*v[j];}
    for(let i=k+2;i<n;i++) H[i][k]=0;
  }
}
function hessEig(H,n){
  const out=[],E=Number.EPSILON,v=[0,0,0];
  let norm=0;for(let i=0;i<n;i++) for(let j=Math.max(0,i-1);j<n;j++) norm+=Math.abs(H[i][j]);
  const refl=(x,y,z)=>{const nx=Math.hypot(x,y,z);if(nx===0) return 0;v[0]=x-(x>0?-nx:nx);v[1]=y;v[2]=z;const vn=v[0]*v[0]+y*y+z*z;return vn>0?2/vn:0;};
  let hi=n-1,its=0,total=0;
  while(hi>=0){
    let l=hi;
    while(l>0){const s=Math.abs(H[l-1][l-1])+Math.abs(H[l][l]);if(Math.abs(H[l][l-1])<=E*(s||norm)){H[l][l-1]=0;break;}l--;}
    if(l===hi){out.push({re:H[hi][hi],im:0});hi--;its=0;continue;}
    if(l===hi-1){
      const a=H[hi-1][hi-1],b=H[hi-1][hi],c=H[hi][hi-1],d=H[hi][hi],m=(a+d)/2,disc=(a-d)*(a-d)/4+b*c;
      if(disc>=0){const s=Math.sqrt(disc),e1=m+(m>=0?s:-s),e2=e1!==0?(a*d-b*c)/e1:m-s;out.push({re:e1,im:0},{re:e2,im:0});}
      else{const s=Math.sqrt(-disc);out.push({re:m,im:s},{re:m,im:-s});}
      hi-=2;its=0;continue;
    }
    if(++its>60||++total>60*n) throw new Error('eigenvalue iteration did not converge');
    let s,t;
    if(its%11===10){const w=Math.abs(H[hi][hi-1])+Math.abs(H[hi-1][hi-2]);s=1.5*w;t=w*w;}
    else{s=H[hi-1][hi-1]+H[hi][hi];t=H[hi-1][hi-1]*H[hi][hi]-H[hi-1][hi]*H[hi][hi-1];}
    let x=H[l][l]*H[l][l]+H[l][l+1]*H[l+1][l]-s*H[l][l]+t,y=H[l+1][l]*(H[l][l]+H[l+1][l+1]-s),z=H[l+1][l]*H[l+2][l+1];
    for(let k=l;k<=hi-2;k++){
      const b=refl(x,y,z);
      if(b){
        for(let j=Math.max(l,k-1);j<=hi;j++){const q=b*(v[0]*H[k][j]+v[1]*H[k+1][j]+v[2]*H[k+2][j]);H[k][j]-=q*v[0];H[k+1][j]-=q*v[1];H[k+2][j]-=q*v[2];}
        const r=Math.min(k+3,hi);
        for(let i=l;i<=r;i++){const q=b*(H[i][k]*v[0]+H[i][k+1]*v[1]+H[i][k+2]*v[2]);H[i][k]-=q*v[0];H[i][k+1]-=q*v[1];H[i][k+2]-=q*v[2];}
        if(k>l){H[k+1][k-1]=0;H[k+2][k-1]=0;}
      }
      x=H[k+1][k];y=H[k+2][k];z=k<hi-2?H[k+3][k]:0;
    }
    const b=refl(x,y,0);
    if(b){
      for(let j=hi-2;j<=hi;j++){const q=b*(v[0]*H[hi-1][j]+v[1]*H[hi][j]);H[hi-1][j]-=q*v[0];H[hi][j]-=q*v[1];}
      for(let i=l;i<=hi;i++){const q=b*(H[i][hi-1]*v[0]+H[i][hi]*v[1]);H[i][hi-1]-=q*v[0];H[i][hi]-=q*v[1];}
      H[hi][hi-2]=0;
    }
  }
  return out;
}
function eig1(a,n){ // a: 1-based (n+1)x(n+1) array of rows
  const H=[];for(let i=1;i<=n;i++) H.push(Float64Array.from(a[i].subarray(1)));
  balanceM(H,n);toHessenberg(H,n);return hessEig(H,n);
}
const mat=(r,c=r)=>Array.from({length:r},()=>new Float64Array(c));
const one=n=>Array.from({length:n+1},()=>new Float64Array(n+1));

/* ---------- equilibria, linearization, characteristic roots ---------- */
function rhsEq(M,P,x,out){const D=new Float64Array(M.refs.length);for(let r=0;r<M.refs.length;r++) D[r]=x[M.refs[r].v];M.f(0,x,D,P,out);}
const nrm=v=>{let s=0;for(const a of v) s+=a*a;return Math.sqrt(s);};
function newton(M,P,x0){
  const n=M.n;let x=Float64Array.from(x0);const F=new Float64Array(n),f1=new Float64Array(n),f2=new Float64Array(n);
  rhsEq(M,P,x,F);let nf=nrm(F);
  for(let it=0;it<60;it++){
    if(!isFinite(nf)) return null;
    if(nf<1e-12) break;
    const J=mat(n);
    for(let j=0;j<n;j++){const e=1e-7*(1+Math.abs(x[j]));const xp=x.slice();xp[j]+=e;rhsEq(M,P,xp,f1);xp[j]-=2*e;rhsEq(M,P,xp,f2);for(let i=0;i<n;i++) J[i][j]=(f1[i]-f2[i])/(2*e);}
    const dx=solveLin(J,Array.from(F,v=>-v));
    if(!dx) return null;
    let lam=1,xt,nt;
    for(;;){xt=x.map((v,i)=>v+lam*dx[i]);rhsEq(M,P,xt,F);nt=nrm(F);if(nt<nf||lam<1e-4) break;lam/=2;}
    x=xt;nf=nt;
    if(lam*nrm(dx)<1e-14*(1+nrm(x))) break;
  }
  rhsEq(M,P,x,F);
  return nrm(F)<1e-8*(1+nrm(x))?x:null;
}
function linearize(M,P,x){
  const n=M.n,R=M.refs,G=M.groups.length,D0=new Float64Array(R.length);
  R.forEach((r,k)=>D0[k]=x[r.v]);
  const A=mat(n),B=Array.from({length:G},()=>mat(n)),f1=new Float64Array(n),f2=new Float64Array(n);
  for(let j=0;j<n;j++){const e=1e-6*(1+Math.abs(x[j]));const xp=Float64Array.from(x);xp[j]+=e;M.f(0,xp,D0,P,f1);xp[j]-=2*e;M.f(0,xp,D0,P,f2);for(let i=0;i<n;i++) A[i][j]=(f1[i]-f2[i])/(2*e);}
  for(let r=0;r<R.length;r++){const e=1e-6*(1+Math.abs(D0[r]));const D=D0.slice();D[r]+=e;M.f(0,x,D,P,f1);D[r]-=2*e;M.f(0,x,D,P,f2);for(let i=0;i<n;i++) B[R[r].g][i][R[r].v]+=(f1[i]-f2[i])/(2*e);}
  return {A,B,tau:M.groups.map(g=>g.tau(P))};
}
const chebC={};
function cheb(N){
  if(chebC[N]) return chebC[N];
  const x=[],c=[];for(let j=0;j<=N;j++){x.push(Math.cos(Math.PI*j/N));c.push((j===0||j===N?2:1)*(j%2?-1:1));}
  const D=mat(N+1);
  for(let i=0;i<=N;i++){let s=0;for(let j=0;j<=N;j++) if(i!==j){D[i][j]=c[i]/c[j]/(x[i]-x[j]);s+=D[i][j];}D[i][i]=-s;}
  return chebC[N]={x,D};
}
function cdet(Re,Im,n){
  let dr=1,di=0;
  for(let c=0;c<n;c++){
    let p=c,best=-1;
    for(let r=c;r<n;r++){const m=Re[r][c]*Re[r][c]+Im[r][c]*Im[r][c];if(m>best){best=m;p=r;}}
    if(best===0) return [0,0];
    if(p!==c){[Re[c],Re[p]]=[Re[p],Re[c]];[Im[c],Im[p]]=[Im[p],Im[c]];dr=-dr;di=-di;}
    const pr=Re[c][c],pi=Im[c][c],t=dr*pr-di*pi;di=dr*pi+di*pr;dr=t;
    const den=pr*pr+pi*pi;
    for(let r=c+1;r<n;r++){
      const ar=Re[r][c],ai=Im[r][c];if(!ar&&!ai) continue;
      const fr=(ar*pr+ai*pi)/den,fi=(ai*pr-ar*pi)/den;
      for(let k=c;k<n;k++){const br=Re[c][k],bi=Im[c][k];Re[r][k]-=fr*br-fi*bi;Im[r][k]-=fr*bi+fi*br;}
    }
  }
  return [dr,di];
}
function charDet(L,re,im){
  const {A,B,tau}=L,n=A.length,Re=mat(n),Im=mat(n);
  for(let i=0;i<n;i++){for(let j=0;j<n;j++) Re[i][j]=-A[i][j];Re[i][i]+=re;Im[i][i]+=im;}
  for(let g=0;g<B.length;g++){
    const e=Math.exp(-re*tau[g]),c=e*Math.cos(im*tau[g]),s=-e*Math.sin(im*tau[g]);
    for(let i=0;i<n;i++) for(let j=0;j<n;j++){const b=B[g][i][j];if(b){Re[i][j]-=b*c;Im[i][j]-=b*s;}}
  }
  return cdet(Re,Im,n);
}
function refineRoot(L,re,im){
  let zr=re,zi=im;
  for(let it=0;it<40;it++){
    const [fr,fi]=charDet(L,zr,zi),e=1e-6*(1+Math.hypot(zr,zi));
    const [ar,ai]=charDet(L,zr+e,zi),[br,bi]=charDet(L,zr-e,zi);
    const dr=(ar-br)/(2*e),di=(ai-bi)/(2*e),den=dr*dr+di*di;
    if(!(den>0)) return null;
    const sr=(fr*dr+fi*di)/den,si=(fi*dr-fr*di)/den;
    zr-=sr;zi-=si;
    if(!isFinite(zr)||!isFinite(zi)) return null;
    if(Math.hypot(sr,si)<1e-13*(1+Math.hypot(zr,zi))) break;
  }
  if(Math.hypot(zr-re,zi-im)>0.05*(1+Math.hypot(re,im))) return null;
  return [zr,zi];
}
function spectrum(L,N,nref=8){
  const {A,B,tau}=L,n=A.length,A0=A.map(r=>Float64Array.from(r)),dl=[];
  for(let g=0;g<B.length;g++){if(tau[g]<1e-12){for(let i=0;i<n;i++) for(let j=0;j<n;j++) A0[i][j]+=B[g][i][j];}else dl.push(g);}
  let raw;
  if(!dl.length){const a=one(n);for(let i=0;i<n;i++) for(let j=0;j<n;j++) a[i+1][j+1]=A0[i][j];raw=eig1(a,n);}
  else{
    const tm=Math.max(...dl.map(g=>tau[g])),{x:xs,D:Dm}=cheb(N),S=n*(N+1),a=one(S);
    for(let i=0;i<n;i++) for(let j=0;j<n;j++) a[i+1][j+1]=A0[i][j];
    const bw=j=>(j%2?-1:1)*(j===0||j===N?0.5:1);
    for(const g of dl){
      const xg=1-2*tau[g]/tm,wl=new Float64Array(N+1);let ws=0,hit=-1;
      for(let m=0;m<=N;m++){const d=xg-xs[m];if(Math.abs(d)<1e-14){hit=m;break;}wl[m]=bw(m)/d;ws+=wl[m];}
      if(hit>=0){wl.fill(0);wl[hit]=1;}else for(let m=0;m<=N;m++) wl[m]/=ws;
      for(let m=0;m<=N;m++) if(wl[m]) for(let i=0;i<n;i++) for(let j=0;j<n;j++) a[i+1][m*n+j+1]+=B[g][i][j]*wl[m];
    }
    const sc=2/tm;
    for(let r=1;r<=N;r++) for(let m=0;m<=N;m++){const v=sc*Dm[r][m];if(v) for(let c=0;c<n;c++) a[r*n+c+1][m*n+c+1]=v;}
    raw=eig1(a,S);
  }
  raw.sort((p,q)=>q.re-p.re);
  const out=[];let cnt=0;
  for(const z of raw){
    if(z.im<-1e-10) continue;
    let re=z.re,im=Math.max(z.im,0),ok=false;
    if(cnt<nref&&dl.length){cnt++;const r=refineRoot(L,re,im);if(r){re=r[0];im=Math.abs(r[1])<1e-10?0:Math.abs(r[1]);ok=true;}}
    else if(!dl.length) ok=true;
    if(ok&&out.some(o=>o.ok&&Math.hypot(o.re-re,o.im-im)<1e-7*(1+Math.hypot(re,im)))) continue;
    out.push({re,im,ok});
    if(im>1e-10) out.push({re,im:-im,ok});
  }
  out.sort((p,q)=>(q.re-p.re)||(q.im-p.im));
  return out;
}

/* ---------- plotting ---------- */
const PAL={};
function readPal(){for(const el of $$('#pal i')) PAL[el.dataset.k]=getComputedStyle(el).color;}
const col=c=>PAL[c]||c;
const rgbOf=s=>{const m=String(s).match(/[\d.]+/g);return m?m.slice(0,3).map(Number):[0,0,0];};
const mix=(a,b,t)=>a.map((v,i)=>Math.round(v+(b[i]-v)*t));
function niceStep(span,count){const raw=span/count,p=10**Math.floor(Math.log10(raw)),f=raw/p;return (f<1.5?1:f<3?2:f<7?5:10)*p;}
function ticks(a,b,count){if(!(b>a)||!isFinite(a)||!isFinite(b)) return [];const s=niceStep(b-a,count),out=[];for(let v=Math.ceil(a/s)*s;v<=b+s*1e-9&&out.length<50;v+=s) out.push(Math.abs(v)<s*1e-9?0:v);return out;}
const FONT='13px Geist, system-ui, -apple-system, sans-serif';
const plots=[];
class Plot{
  constructor(id,o={}){
    this.host=document.getElementById(id);this.o=o;
    this.c=document.createElement('canvas');this.tip=document.createElement('div');this.tip.className='tip';
    this.host.append(this.c,this.tip);
    this.ser=[];this.view=null;this.drag=null;this.msg='';
    this.ro=new ResizeObserver(()=>this.draw());this.ro.observe(this.host);
    plots.push(this);
    const pos=e=>{const r=this.c.getBoundingClientRect();return [e.clientX-r.left,e.clientY-r.top];};
    this.c.addEventListener('pointerdown',e=>{const [x,y]=pos(e);if(!this.inside(x,y)) return;this.drag={x0:x,y0:y,x1:x,y1:y};});
    this.c.addEventListener('pointermove',e=>{const [x,y]=pos(e);if(this.drag){this.drag.x1=x;this.drag.y1=y;if(Math.abs(x-this.drag.x0)>6){try{this.c.setPointerCapture(e.pointerId);}catch(_){}}this.draw();return;}this.hover(x,y);});
    this.c.addEventListener('pointerleave',()=>{this.tip.style.display='none';});
    this.c.addEventListener('pointercancel',()=>{this.drag=null;this.draw();});
    this.c.addEventListener('pointerup',()=>{
      const d=this.drag;this.drag=null;if(!d) return;
      if(Math.abs(d.x1-d.x0)>6&&Math.abs(d.y1-d.y0)>6){
        this.view=[this.ix(Math.min(d.x0,d.x1)),this.ix(Math.max(d.x0,d.x1)),this.iy(Math.max(d.y0,d.y1)),this.iy(Math.min(d.y0,d.y1))];this.draw();
      }else{this.draw();if(this.o.click) this.o.click(this.ix(d.x0),this.iy(d.y0));}
    });
    this.c.addEventListener('dblclick',()=>{this.view=null;this.draw();});
  }
  set(d){this.ser=d.ser||[];this.xr=d.xr;this.yr=d.yr;this.msg=d.msg||'';if(d.xl!==undefined) this.o.xl=d.xl;if(d.yl!==undefined) this.o.yl=d.yl;if(!d.keep) this.view=null;this.draw();}
  bounds(){
    let x0=Infinity,x1=-Infinity,y0=Infinity,y1=-Infinity;
    for(const s of this.ser){
      if(s.type==='heat'){x0=Math.min(x0,s.x0);x1=Math.max(x1,s.x1);y0=Math.min(y0,s.y0);y1=Math.max(y1,s.y1);continue;}
      if(!s.x||s.nob) continue;
      for(let i=0;i<s.x.length;i++){const a=s.x[i],b=s.y[i];if(isFinite(a)&&isFinite(b)){if(a<x0)x0=a;if(a>x1)x1=a;if(b<y0)y0=b;if(b>y1)y1=b;}}
    }
    if(!isFinite(x0)){x0=0;x1=1;}if(!isFinite(y0)){y0=0;y1=1;}
    if(this.xr){x0=this.xr[0];x1=this.xr[1];}else if(x1-x0<1e-12*(1+Math.abs(x0))){x0-=0.5;x1+=0.5;}
    if(this.yr){y0=this.yr[0];y1=this.yr[1];}else{if(y1-y0<1e-9*(1+Math.abs(y0))){const c=y0;y0=c-0.5*(1e-3+Math.abs(c)*0.1);y1=c+0.5*(1e-3+Math.abs(c)*0.1);}const p=(y1-y0)*0.06;y0-=p;y1+=p;}
    return [x0,x1,y0,y1];
  }
  inside(x,y){const m=this.m;return m&&x>=m.l&&x<=this.w-m.r&&y>=m.t&&y<=this.h-m.b;}
  sx(v){return this.m.l+(v-this.r[0])/(this.r[1]-this.r[0])*(this.w-this.m.l-this.m.r);}
  sy(v){return this.h-this.m.b-(v-this.r[2])/(this.r[3]-this.r[2])*(this.h-this.m.t-this.m.b);}
  ix(p){return this.r[0]+(p-this.m.l)/(this.w-this.m.l-this.m.r)*(this.r[1]-this.r[0]);}
  iy(p){return this.r[2]+(this.h-this.m.b-p)/(this.h-this.m.t-this.m.b)*(this.r[3]-this.r[2]);}
  hover(x,y){
    if(!this.inside(x,y)){this.tip.style.display='none';return;}
    const X=this.ix(x),Y=this.iy(y),ex=this.o.hover?this.o.hover(X,Y):'';
    this.tip.textContent=`${this.o.xl||'x'} ${fmt(X)}, ${this.o.yl||'y'} ${fmt(Y)}${ex?' · '+ex:''}`;
    this.tip.style.display='block';
    const tw=this.tip.offsetWidth;
    this.tip.style.left=Math.max(0,Math.min(x+12,this.w-tw-4))+'px';this.tip.style.top=Math.max(0,y-34)+'px';
  }
  draw(){
    const w=this.host.clientWidth,h=this.host.clientHeight;if(!w||!h) return;
    const dpr=window.devicePixelRatio||1;
    if(this.c.width!==Math.round(w*dpr)||this.c.height!==Math.round(h*dpr)){this.c.width=Math.round(w*dpr);this.c.height=Math.round(h*dpr);}
    const g=this.c.getContext('2d');g.setTransform(dpr,0,0,dpr,0,0);g.clearRect(0,0,w,h);
    this.w=w;this.h=h;this.m={l:60,r:16,t:14,b:44};
    this.r=this.view||this.bounds();
    const m=this.m,[x0,x1,y0,y1]=this.r;
    g.font=FONT;g.lineWidth=1;
    const xt=ticks(x0,x1,Math.max(3,Math.floor((w-m.l-m.r)/90))),yt=ticks(y0,y1,Math.max(3,Math.floor((h-m.t-m.b)/50)));
    g.strokeStyle=col('grid');g.beginPath();
    for(const v of xt){const X=Math.round(this.sx(v))+0.5;g.moveTo(X,m.t);g.lineTo(X,h-m.b);}
    for(const v of yt){const Y=Math.round(this.sy(v))+0.5;g.moveTo(m.l,Y);g.lineTo(w-m.r,Y);}
    g.stroke();
    g.save();g.beginPath();g.rect(m.l,m.t,w-m.l-m.r,h-m.t-m.b);g.clip();
    for(const s of this.ser) this.series(g,s);
    g.restore();
    g.strokeStyle=col('line');g.strokeRect(m.l+0.5,m.t+0.5,w-m.l-m.r-1,h-m.t-m.b-1);
    g.fillStyle=col('mute');g.textAlign='center';g.textBaseline='top';
    const tf=v=>{const a=Math.abs(v);return (a!==0&&(a<1e-3||a>=1e5))?v.toExponential(1):String(+v.toPrecision(6));};
    for(const v of xt) g.fillText(tf(v),this.sx(v),h-m.b+6);
    g.textAlign='right';g.textBaseline='middle';
    for(const v of yt) g.fillText(tf(v),m.l-6,this.sy(v));
    g.fillStyle=col('ink');g.textAlign='center';g.textBaseline='bottom';
    if(this.o.xl) g.fillText(this.o.xl,m.l+(w-m.l-m.r)/2,h-4);
    if(this.o.yl){g.save();g.translate(14,m.t+(h-m.t-m.b)/2);g.rotate(-Math.PI/2);g.textBaseline='middle';g.fillText(this.o.yl,0,0);g.restore();}
    if(this.msg){g.fillStyle=col('mute');g.textAlign='center';g.textBaseline='middle';g.fillText(this.msg,m.l+(w-m.l-m.r)/2,m.t+(h-m.t-m.b)/2);}
    if(this.drag&&Math.abs(this.drag.x1-this.drag.x0)>6){const d=this.drag;g.fillStyle='rgba(255,79,0,0.12)';g.strokeStyle=col('acc');g.fillRect(Math.min(d.x0,d.x1),Math.min(d.y0,d.y1),Math.abs(d.x1-d.x0),Math.abs(d.y1-d.y0));g.strokeRect(Math.min(d.x0,d.x1),Math.min(d.y0,d.y1),Math.abs(d.x1-d.x0),Math.abs(d.y1-d.y0));}
  }
  series(g,s){
    const c=col(s.c||'ink');g.globalAlpha=s.a??1;g.strokeStyle=c;g.fillStyle=c;g.lineWidth=s.w||1.6;g.setLineDash(s.dash||[]);
    const m=this.m;
    if(s.type==='line'){
      g.beginPath();let pen=false,lx=NaN,ly=NaN;
      for(let i=0;i<s.x.length;i++){const a=s.x[i],b=s.y[i];if(!isFinite(a)||!isFinite(b)){pen=false;continue;}const X=this.sx(a),Y=this.sy(b);if(pen) g.lineTo(X,Y);else g.moveTo(X,Y);pen=true;lx=X;ly=Y;}
      g.stroke();
      if(s.label&&isFinite(lx)){g.globalAlpha=1;g.setLineDash([]);g.font='600 '+FONT;g.textAlign='right';g.textBaseline='bottom';g.fillText(s.label,Math.min(lx,this.w-m.r-4),Math.max(ly-4,m.t+16));g.font=FONT;}
    }else if(s.type==='pts'){
      const r=s.r||1.6,cs=s.cs;
      for(let i=0;i<s.x.length;i++){const a=s.x[i],b=s.y[i];if(!isFinite(a)||!isFinite(b)) continue;if(cs) g.fillStyle=cs[i];g.fillRect(this.sx(a)-r/2,this.sy(b)-r/2,r,r);}
    }else if(s.type==='heat'){
      if(!s.cv){s.cv=document.createElement('canvas');s.cv.width=s.nx;s.cv.height=s.ny;s.cv.getContext('2d').putImageData(new ImageData(s.rgba,s.nx,s.ny),0,0);}
      g.imageSmoothingEnabled=false;const X0=this.sx(s.x0),X1=this.sx(s.x1),Y0=this.sy(s.y1),Y1=this.sy(s.y0);g.drawImage(s.cv,X0,Y0,X1-X0,Y1-Y0);
    }else if(s.type==='seg'){
      g.beginPath();for(let i=0;i<s.s.length;i+=4){g.moveTo(this.sx(s.s[i]),this.sy(s.s[i+1]));g.lineTo(this.sx(s.s[i+2]),this.sy(s.s[i+3]));}g.stroke();
    }else if(s.type==='vline'||s.type==='hline'){
      g.beginPath();
      if(s.type==='vline'){const X=this.sx(s.v);g.moveTo(X,m.t);g.lineTo(X,this.h-m.b);g.stroke();if(s.label){g.setLineDash([]);g.globalAlpha=1;g.textAlign=X>this.w-120?'right':'left';g.textBaseline='top';g.fillText(s.label,X+(X>this.w-120?-5:5),m.t+4+(s.ly||0));}}
      else{const Y=this.sy(s.v);g.moveTo(m.l,Y);g.lineTo(this.w-m.r,Y);g.stroke();if(s.label){g.setLineDash([]);g.globalAlpha=1;g.textAlign='left';g.textBaseline='bottom';g.fillText(s.label,m.l+6,Y-3);}}
    }else if(s.type==='mark'){
      for(let i=0;i<s.x.length;i++){
        const X=this.sx(s.x[i]),Y=this.sy(s.y[i]),r=s.r||5;if(!isFinite(X)||!isFinite(Y)) continue;
        g.setLineDash([]);g.beginPath();
        if(s.shape==='plus'){g.lineWidth=2.5;g.moveTo(X-r,Y);g.lineTo(X+r,Y);g.moveTo(X,Y-r);g.lineTo(X,Y+r);g.stroke();}
        else{g.arc(X,Y,r,0,7);if(s.hollow){g.lineWidth=1.4;g.stroke();}else g.fill();}
        if(s.labels&&s.labels[i]){g.globalAlpha=1;g.font='600 '+FONT;g.textAlign='left';g.textBaseline='bottom';g.fillText(s.labels[i],X+7,Y-5);g.font=FONT;}
      }
    }
    g.globalAlpha=1;g.setLineDash([]);
  }
}
class P3{
  constructor(id){
    this.host=document.getElementById(id);this.c=document.createElement('canvas');this.host.append(this.c);
    this.yaw=0.7;this.pitch=0.45;this.d=null;
    this.ro=new ResizeObserver(()=>this.draw());this.ro.observe(this.host);
    let drag=null;
    this.c.style.touchAction='none';
    this.c.addEventListener('pointerdown',e=>{drag=[e.clientX,e.clientY];this.c.setPointerCapture(e.pointerId);});
    this.c.addEventListener('pointermove',e=>{if(!drag) return;this.yaw+=(e.clientX-drag[0])*0.01;this.pitch=Math.max(-1.5,Math.min(1.5,this.pitch+(e.clientY-drag[1])*0.01));drag=[e.clientX,e.clientY];this.draw();});
    this.c.addEventListener('pointerup',()=>{drag=null;});
  }
  set(d){this.d=d;this.draw();}
  draw(){
    const w=this.host.clientWidth,h=this.host.clientHeight;if(!w||!h) return;
    const dpr=window.devicePixelRatio||1;this.c.width=Math.round(w*dpr);this.c.height=Math.round(h*dpr);
    const g=this.c.getContext('2d');g.setTransform(dpr,0,0,dpr,0,0);g.clearRect(0,0,w,h);g.font=FONT;
    const d=this.d;
    if(!d||d.x.length<3){g.fillStyle=col('mute');g.textAlign='center';g.fillText(d&&d.msg?d.msg:'No data',w/2,h/2);return;}
    const nz=a=>{let lo=Infinity,hi=-Infinity;for(const v of a){if(v<lo)lo=v;if(v>hi)hi=v;}const s=hi-lo||1;return v=>2*(v-lo)/s-1;};
    const fx=nz(d.x),fy=nz(d.y),fz=nz(d.z),cy=Math.cos(this.yaw),sy=Math.sin(this.yaw),cp=Math.cos(this.pitch),sp=Math.sin(this.pitch),S=Math.min(w,h)*0.33,cx=w/2,cyy=h/2;
    const pr=(x,y,z)=>{const X=x*cy-y*sy,Y=x*sy+y*cy;return [cx+S*X,cyy-S*(z*cp-Y*sp),z*sp+Y*cp];};
    g.strokeStyle=col('line');g.lineWidth=1;g.beginPath();
    const E=[[-1,-1,-1,1,-1,-1],[-1,-1,-1,-1,1,-1],[-1,-1,-1,-1,-1,1],[1,1,-1,-1,1,-1],[1,1,-1,1,-1,-1],[1,-1,-1,1,-1,1],[-1,1,-1,-1,1,1],[-1,-1,1,1,-1,1],[-1,-1,1,-1,1,1],[1,1,1,-1,1,1],[1,1,1,1,-1,1],[1,1,1,1,1,-1]];
    for(const e of E){const a=pr(e[0],e[1],e[2]),b=pr(e[3],e[4],e[5]);g.moveTo(a[0],a[1]);g.lineTo(b[0],b[1]);}
    g.stroke();
    g.fillStyle=col('mute');g.textAlign='center';g.textBaseline='middle';
    const lab=(t,x,y,z)=>{const p=pr(x,y,z);g.fillText(t,p[0],p[1]);};
    lab(d.lx,1.25,-1,-1);lab(d.ly,-1,1.25,-1);lab(d.lz,-1,-1,1.2);
    const n=d.x.length,P=new Array(n);
    for(let i=0;i<n;i++) P[i]=pr(fx(d.x[i]),fy(d.y[i]),fz(d.z[i]));
    const bins=6;g.strokeStyle=col(d.c||'acc');g.lineWidth=1.2;
    for(let b=0;b<bins;b++){
      g.globalAlpha=0.25+0.75*(b+1)/bins;g.beginPath();
      for(let i=1;i<n;i++){const dep=(P[i][2]+1.8)/3.6,bb=Math.min(bins-1,Math.max(0,Math.floor(dep*bins)));if(bb!==b) continue;g.moveTo(P[i-1][0],P[i-1][1]);g.lineTo(P[i][0],P[i][1]);}
      g.stroke();
    }
    g.globalAlpha=1;
  }
}

/* ---------- presets ---------- */
const PRESETS=[
 {id:'mg',name:'Mackey–Glass (blood cell production)',eq:"x' = beta*x(t-tau)/(1 + x(t-tau)^n) - gamma*x",
  par:'beta = 0.2 [0, 0.5]\ngamma = 0.1 [0.01, 0.3]\nn = 10 [1, 20]\ntau = 17 [0, 40]',hist:'x = 0.5',h:0.1,T:1000,
  chart:{x:'tau',xr:[0.5,30],y:'n',yr:[1,20]},bif:{p:'tau',r:[2,30],K:150,v:'x',tr:1000,rec:600},scan:{p:'tau',r:[0,30]},ly:{k:3,tr:500,T:10000,R:10},ps:4000,
  note:`<p>Mackey &amp; Glass (1977): cells x are produced in response to a past level x(t−τ) and cleared at rate γ. The positive equilibrium is x* = (β/γ − 1)<sup>1/n</sup>, which is 1 here.</p><ul><li>Scan τ in the Spectrum tab to find where x* loses stability by a Hopf bifurcation.</li><li>Compute the bifurcation diagram over τ: period doubling, then chaos.</li><li>At τ = 17 the attractor is chaotic: compute 3 Lyapunov exponents.</li></ul>`},
 {id:'hut',name:'Hutchinson (delayed logistic growth)',eq:"N' = r*N*(1 - N(t-tau)/K)",par:'r = 1 [0, 3]\nK = 1 [0.1, 5]\ntau = 1.8 [0, 4]',hist:'N = 0.5',h:0.01,T:80,
  chart:{x:'tau',xr:[0,3],y:'r',yr:[0.05,3]},bif:{p:'tau',r:[0.5,3],K:120,v:'N',tr:300,rec:150},scan:{p:'tau',r:[0,3]},ly:{k:2,tr:200,T:2000,R:2},ps:1000,
  note:`<p>Hutchinson (1948): logistic growth where crowding acts with a delay τ. The equilibrium N = K is stable exactly when rτ &lt; π/2; past that, a Hopf bifurcation produces oscillations of period close to 4τ.</p><ul><li>Drag τ across 1.571 with r = 1 and watch the readout change.</li><li>The stability chart (τ, r) shows the hyperbola rτ = π/2.</li><li>Check that the Hopf frequency ω equals r at the boundary.</li></ul>`},
 {id:'lin',name:'Linear scalar (Hayes stability region)',eq:"x' = a*x + b*x(t-tau)",par:'a = -0.5 [-3, 2]\nb = -1.5 [-4, 2]\ntau = 1 [0, 5]',hist:'x = 1',h:0.01,T:40,
  chart:{x:'a',xr:[-3,2],y:'b',yr:[-4,2]},bif:{p:'tau',r:[0,3],K:60,v:'x',tr:50,rec:30},scan:{p:'tau',r:[0,4]},ly:{k:2,tr:20,T:200,R:1},ps:200,
  note:`<p>The test equation of delay stability. Stable for every τ when a &lt; −|b| (Hayes). When b &lt; −|a| it is stable only for τ &lt; τ* = arccos(−a/b)/√(b²−a²), which is 1.351 for a = −0.5, b = −1.5.</p><ul><li>Run the margin scan over τ and compare with τ*.</li><li>Stability chart on (a, b): the region shrinks as τ grows.</li><li>Linear equations have no limit cycles: beyond τ* solutions grow without bound.</li></ul>`},
 {id:'osc',name:'Delayed feedback oscillator (stability switches)',eq:"x' = v\nv' = -2*zeta*v - x - k*tanh(x(t-tau))",par:'zeta = 0.05 [0, 0.5]\nk = 0.5 [-1.5, 1.5]\ntau = 3 [0, 25]',hist:'x = 0.1\nv = 0',h:0.02,T:300,
  chart:{x:'tau',xr:[0,25],y:'k',yr:[-1,1]},bif:{p:'tau',r:[0,25],K:200,v:'x',tr:600,rec:200},scan:{p:'tau',r:[0,25]},ly:{k:3,tr:300,T:3000,R:5},ps:2000,
  note:`<p>A lightly damped oscillator with delayed saturating feedback. Roots cross the imaginary axis at the two frequencies solving (1−ω²)² + 4ζ²ω² = k², so as τ grows the equilibrium can lose and regain stability several times: <em>stability switches</em>.</p><ul><li>Scan τ from 0 to 25 and count the crossings.</li><li>Stability chart (τ, k): a striped region.</li><li>In the bifurcation diagram, oscillations appear and vanish with τ.</li></ul>`},
 {id:'ike',name:'Ikeda (optical ring cavity)',eq:"x' = -x + mu*sin(x(t-tau))",par:'mu = 3 [0, 8]\ntau = 5 [0, 20]',hist:'x = 0.5',h:0.02,T:400,
  chart:{x:'tau',xr:[0,20],y:'mu',yr:[0,8]},bif:{p:'mu',r:[0.5,8],K:200,v:'x',tr:600,rec:300},scan:{p:'mu',r:[0,8]},ly:{k:3,tr:300,T:4000,R:5},ps:2000,
  note:`<p>Ikeda's model of light in a ring cavity with delayed nonlinear feedback. At μ = 1 the zero state loses stability through a real root (a pitchfork, ω = 0), unlike the Hopf crossings elsewhere.</p><ul><li>Scan μ in the Spectrum tab and note the crossing types.</li><li>Bifurcation diagram over μ: periodic windows and chaos.</li><li>Large τ gives high-dimensional chaos: compare Lyapunov spectra for τ = 5 and τ = 15.</li></ul>`},
 {id:'two',name:'Two delays (τ₁, τ₂ stability chart)',eq:"x' = -a*tanh(x(t-tau1)) - b*tanh(x(t-tau2))",par:'a = 1 [0, 2]\nb = 0.6 [0, 2]\ntau1 = 1 [0, 4]\ntau2 = 2 [0, 4]',hist:'x = 0.5',h:0.01,T:100,
  chart:{x:'tau1',xr:[0,4],y:'tau2',yr:[0,4]},bif:{p:'tau2',r:[0,4],K:120,v:'x',tr:300,rec:150},scan:{p:'tau2',r:[0,4]},ly:{k:2,tr:200,T:2000,R:2},ps:1000,
  note:`<p>Negative feedback acting through two delays. The stability region in the (τ₁, τ₂) plane is bounded by crossing curves where λ = iω, and it need not be monotone: increasing one delay can sometimes restore stability.</p><ul><li>Compute the stability chart over (τ₁, τ₂).</li><li>Click points on both sides of the boundary and compare the time series.</li></ul>`},
 {id:'pp',name:'Predator–prey with delayed self-regulation',eq:"N' = r*N*(1 - N(t-tau)/K) - a*N*P\nP' = -d*P + c*a*N*P",par:'r = 1 [0, 3]\nK = 3 [0.5, 6]\na = 1 [0.1, 3]\nc = 1 [0.1, 3]\nd = 0.5 [0.05, 2]\ntau = 1 [0, 6]',hist:'N = 1\nP = 0.5',h:0.01,T:200,
  chart:{x:'tau',xr:[0,6],y:'K',yr:[0.6,6]},bif:{p:'tau',r:[0,6],K:120,v:'N',tr:400,rec:200},scan:{p:'tau',r:[0,6]},ly:{k:3,tr:300,T:3000,R:3},ps:2000,
  note:`<p>Logistic prey whose crowding acts with a delay, eaten by a predator. Without delay the coexistence state N* = d/(ca) is a stable spiral; the delay drives it through a Hopf bifurcation into a predator–prey cycle.</p><ul><li>Phase portrait N vs P shows the cycle.</li><li>Stability chart (τ, K): richer prey (larger K) destabilizes at a smaller delay.</li></ul>`},
 {id:'gene',name:'Gene regulation (delayed auto-repression)',eq:"m' = alpha/(1 + p(t-tau)^n) - m\np' = beta*m - p",par:'alpha = 10 [0, 30]\nn = 4 [1, 10]\nbeta = 1 [0.1, 3]\ntau = 3 [0, 10]',hist:'m = 0\np = 0',h:0.01,T:150,
  chart:{x:'tau',xr:[0,10],y:'n',yr:[1,10]},bif:{p:'tau',r:[0,10],K:120,v:'p',tr:300,rec:150},scan:{p:'tau',r:[0,10]},ly:{k:2,tr:200,T:2000,R:2},ps:1500,
  note:`<p>A protein p represses transcription of its own mRNA m after a delay τ for transcription and transport (as in models of Hes1 and the zebrafish segmentation clock). Beyond a threshold delay, steady expression gives way to sustained oscillations.</p><ul><li>Scan τ to find the threshold delay.</li><li>Chart (τ, n): stronger cooperativity n makes oscillation easier.</li></ul>`}
];

/* ---------- state ---------- */
const S={M:null,P:null,h:0.01,T:100,sim:null,cls:null,eqs:[],eqIdx:0,eqRef:null,preset:PRESETS[0]};
const SER=['acc','blue','mag','gray','ink'];
let job=null;const CANCEL={cancel:true};
function startJob(label){if(job) job.cancel=true;const me={cancel:false,last:performance.now(),draw:performance.now()};job=me;$('#job').classList.add('on');$('#jobt').textContent=label;$('#jobb').style.width='0%';return me;}
async function tick(me,frac){const now=performance.now();if(now-me.last>40){if(frac!=null) $('#jobb').style.width=(100*Math.min(1,frac)).toFixed(1)+'%';await new Promise(r=>setTimeout(r,0));me.last=performance.now();}if(me.cancel) throw CANCEL;}
async function runJob(label,fn){const me=startJob(label);try{await fn(me);}catch(e){if(e!==CANCEL){console.error(e);showErr(e.message||String(e));}}finally{if(job===me){job=null;$('#job').classList.remove('on');}}}
function showErr(m){$('#err').textContent=m;}

/* ---------- simulation & classification ---------- */
function simulate(M,P,h,T){
  const D=new DDE(M,P,h,modelHist(M,P)),n=M.n,G=M.groups.length,steps=Math.ceil(T/D.h),every=Math.max(1,Math.ceil(steps/8000));
  const t=[],x=Array.from({length:n},()=>[]),xd=Array.from({length:G},()=>Array.from({length:n},()=>[]));
  const rec=()=>{t.push(D.t);for(let i=0;i<n;i++) x[i].push(D.x[i]);for(let g=0;g<G;g++) for(let i=0;i<n;i++) xd[g][i].push(D.tau[g]<1e-12?D.x[i]:D.val(D.t-D.tau[g],i));};
  rec();
  for(let s=1;s<=steps;s++){D.step();if(D.bad) break;if(s%every===0) rec();}
  const ht=[],hx=Array.from({length:n},()=>[]);
  if(D.tmax>0) for(let j=0;j<=120;j++){const s=-D.tmax+D.tmax*j/120;ht.push(s);for(let i=0;i<n;i++) hx[i].push(M.hist[i](s,P));}
  return {t,x,xd,ht,hx,bad:D.bad,h:D.h,dt:D.h*every,tau:D.tau,final:D.x.slice()};
}
function peaks(y,s0){const pi=[];for(let i=Math.max(1,s0);i<y.length-1;i++) if(y[i]>y[i-1]&&y[i]>=y[i+1]) pi.push(i);return pi;}
function classify(sim){
  if(sim.bad) return {k:'div',short:'diverges',text:'The solution blows up (|x| exceeded 10¹⁰).'};
  const y=sim.x[0],N=y.length,s0=Math.floor(N/2);
  let mn=Infinity,mx=-Infinity,mean=0;for(let i=s0;i<N;i++){mn=Math.min(mn,y[i]);mx=Math.max(mx,y[i]);mean+=y[i];}mean/=N-s0;
  const amp=mx-mn;
  if(amp<1e-6*(1+Math.abs(mean))) return {k:'eq',short:'equilibrium',text:`Settles to an equilibrium near ${fmt(y[N-1])}.`};
  const pk=peaks(y,s0),pv=pk.map(i=>y[i]),pt=pk.map(i=>sim.t[i]);
  if(pv.length<4) return {k:'slow',short:'slow transient',text:'Too few oscillations in the second half to classify; extend the time span T.'};
  const q=Math.max(1,Math.floor(pv.length/4)),a0=pv.slice(0,q).reduce((s,v)=>s+v,0)/q-mean,a1=pv.slice(-q).reduce((s,v)=>s+v,0)/q-mean;
  if(a1<0.85*a0) return {k:'damp',short:'damped oscillation',text:'Damped oscillations: the trajectory spirals into an equilibrium.'};
  if(a1>1.15*a0) return {k:'grow',short:'growing oscillation',text:'Oscillations still growing: unstable equilibrium or a long transient.'};
  const sorted=pv.slice().sort((p,q)=>p-q),tol=0.01*amp;let lv=1;for(let i=1;i<sorted.length;i++) if(sorted[i]-sorted[i-1]>tol) lv++;
  const T=(pt[pt.length-1]-pt[0])/(pt.length-1)*lv;
  if(lv<=8&&pv.length>=2*lv) return {k:'per',short:`periodic · T ≈ ${fmt(T,3)}`,text:lv===1?`Periodic oscillation with period about ${fmt(T,4)} (amplitude ${fmt(amp,3)}).`:`Periodic with ${lv} distinct maxima per cycle, period about ${fmt(T,4)}.`};
  return {k:'chaos',short:'aperiodic',text:'Aperiodic: possibly chaotic or quasi-periodic. Confirm with the Lyapunov tab.'};
}

/* ---------- equilibria ---------- */
function eqInfo(M,P,x,N){const L=linearize(M,P,x);const roots=spectrum(L,N,20);return {x,L,roots,alpha:roots.length?roots[0].re:NaN};}
function findEquilibria(){
  const M=S.M,P=S.P;S.eqs=[];
  if(M.usesT) return;
  const n=M.n,seeds=[],rng=lcg(7);
  for(const e of S.eqs0||[]) seeds.push(e);
  if(S.sim){seeds.push(S.sim.final);const m=S.sim.x.map(a=>{const h=a.slice(a.length>>1);return h.reduce((s,v)=>s+v,0)/h.length;});seeds.push(m);}
  seeds.push(M.hist.map(f=>f(0,P)));seeds.push(new Array(n).fill(0));seeds.push(new Array(n).fill(1));seeds.push(new Array(n).fill(-1));
  for(let k=0;k<10;k++) seeds.push(Array.from({length:n},()=>(rng()-0.5)*6));
  const found=[];
  for(const s of seeds){if(s.some(v=>!isFinite(v))) continue;const x=newton(M,P,s);if(x&&!found.some(y=>nrm(y.map((v,i)=>v-x[i]))<1e-6*(1+nrm(x)))) found.push(x);if(found.length>=8) break;}
  found.sort((a,b)=>a[0]-b[0]);
  const N=+$('#specN').value||40;
  S.eqs=found.map(x=>{try{return eqInfo(M,P,x,N);}catch(e){return {x,roots:[],alpha:NaN};}});
  S.eqs0=found;
  let ref=S.eqRef;
  if(!ref&&S.sim) ref=S.sim.x.map(a=>{const h=a.slice(a.length>>1);return h.reduce((s,v)=>s+v,0)/h.length;});
  S.eqIdx=0;
  if(ref&&S.eqs.length){let bd=Infinity;S.eqs.forEach((e,i)=>{const d=nrm(e.x.map((v,k)=>v-ref[k]));if(d<bd){bd=d;S.eqIdx=i;}});}
}
const curEq=()=>S.eqs[S.eqIdx];

/* ---------- rendering: model panel ---------- */
function buildSliders(){
  const M=S.M;
  $('#sliders').innerHTML=M.params.map((n,j)=>{const [lo,hi]=M.pr[j];return `<div class="sl"><label for="s-${j}">${esc(n)}${M.isDelay[j]?'<small>delay</small>':''}</label><input type="range" id="s-${j}" min="${lo}" max="${hi}" step="${(hi-lo)/1000}" value="${S.P[j]}"><input type="number" id="n-${j}" step="any" value="${+S.P[j].toPrecision(6)}" aria-label="${esc(n)} value"></div>`;}).join('')||'<p class="cap">No parameters.</p>';
  M.params.forEach((n,j)=>{
    const r=$('#s-'+j),b=$('#n-'+j);
    r.addEventListener('input',()=>{b.value=+(+r.value).toPrecision(6);setParam(j,+r.value,false);});
    r.addEventListener('change',()=>setParam(j,+r.value,true));
    b.addEventListener('change',()=>{const v=+b.value;if(!isFinite(v)) return;r.value=v;setParam(j,v,true);});
  });
}
function setParam(j,v,final){
  S.P[j]=v;
  const name=S.M.params[j],re=new RegExp('^(\\s*'+name+'\\s*=\\s*)([^\\[#\\n]*?)(\\s*(\\[[^\\]]*\\])?\\s*(#.*)?)$','m');
  $('#par').value=$('#par').value.replace(re,(_,a,b,c)=>a+(+v.toPrecision(6))+c);
  const steps=S.T/Math.min(S.h,minTau()||S.h);
  if(final||steps<=120000) schedule();
  save();
}
function syncSlider(j){const r=$('#s-'+j),b=$('#n-'+j);if(r){r.value=S.P[j];b.value=+S.P[j].toPrecision(6);}}
const minTau=()=>{let m=Infinity;for(const g of S.M.groups){const t=g.tau(S.P);if(t>1e-12&&t<m) m=t;}return m<Infinity?m:0;};
function renderEqPanel(){
  const M=S.M;
  if(M.usesT){$('#eqlist').innerHTML='<p class="cap">The system depends explicitly on t, so equilibria and characteristic roots are not defined. Simulation still works.</p>';$('#lin').innerHTML='';return;}
  if(!S.eqs.length){$('#eqlist').innerHTML='<p class="cap">No equilibrium found from the trial points.</p>';$('#lin').innerHTML='';return;}
  $('#eqlist').innerHTML=S.eqs.map((e,i)=>`<button class="eqrow" data-i="${i}" aria-pressed="${i===S.eqIdx}"><span>${M.n>1?'x* = ':esc(M.vars[0])+'* = '}${vec(e.x)}</span><span class="tag ${e.alpha<0?'s':'u'}">${e.alpha<0?'stable':'unstable'}</span></button>`).join('')+(S.eqs.length>1?'<p class="cap">Select the equilibrium to analyse.</p>':'');
  const e=curEq(),L=e.L;if(!L){$('#lin').innerHTML='';return;}
  const tab=A=>`<table class="mx">${A.map(r=>`<tr>${Array.from(r,v=>`<td>${fmt(v,3)}</td>`).join('')}</tr>`).join('')}</table>`;
  const dl=M.groups.map((g,k)=>`τ<sub>${k+1}</sub> = ${esc(g.label)} = ${fmt(L.tau[k])}`).join(', ');
  let ce;
  if(M.n===1){
    ce=`λ = ${fmt(L.A[0][0])}`+L.B.map((B,k)=>{const b=B[0][0];return ` ${b<0?'−':'+'} ${fmt(Math.abs(b))}·e<sup>−${fmt(L.tau[k])}λ</sup>`;}).join('');
  }else ce='det(λI − A'+L.B.map((_,k)=>` − B<sub>${k+1}</sub>e<sup>−λτ<sub>${k+1}</sub></sup>`).join('')+') = 0';
  $('#lin').innerHTML=`<div class="cap">${M.groups.length?'Delays: '+dl:'No delays: this is an ODE.'}</div>`+(M.n>1?`<div style="overflow-x:auto">A = ${tab(L.A)}${L.B.map((B,k)=>` B<sub>${k+1}</sub> = ${tab(B)}`).join('')}</div>`:'')+`<div class="ce">${ce}</div>`;
}
function renderRO(){
  const c=S.cls,e=curEq();
  const vt=e?(e.alpha<0?`<span class="cool">stable</span>`:`<span class="hot">unstable${e.roots[0]&&Math.abs(e.roots[0].im)>1e-8?' · oscillatory':' · real root'}</span>`):'<span>—</span>';
  const per=e&&e.roots[0]&&Math.abs(e.roots[0].im)>1e-8?` <small class="cap">2π/ω ≈ ${fmt(2*Math.PI/Math.abs(e.roots[0].im),3)}</small>`:'';
  $('#ro').innerHTML=`<div><b>Simulation</b><span>${esc(c?c.short:'—')}</span></div><div><b>Equilibrium</b><span>${e?vec(e.x):(S.M&&S.M.usesT?'non-autonomous':'none found')}</span></div><div><b>Rightmost root λ</b><span>${e?cplx(e.roots[0]):'—'}${per}</span></div><div><b>Linear stability</b>${vt}</div>`;
}

/* ---------- views ---------- */
const pTs=new Plot('p-ts',{xl:'t',yl:'state'}),pPh=new Plot('p-ph',{}),p3=new P3('p-3d');
const pRoots=new Plot('p-roots',{xl:'Re λ',yl:'Im λ'}),pScan=new Plot('p-scan',{yl:'max Re λ'}),pLoc=new Plot('p-locus',{xl:'Re λ',yl:'Im λ'});
const pChart=new Plot('p-chart',{hover:(x,y)=>chartHover(x,y),click:(x,y)=>chartClick(x,y)});
const pBif=new Plot('p-bif',{click:x=>bifClick(x)}),pBifL=new Plot('p-bifl',{yl:'λ₁',click:x=>bifClick(x)});
const pLy=new Plot('p-lyc',{xl:'time',yl:'exponent estimate'}),pPs=new Plot('p-ps',{xl:'frequency (cycles per time unit)',yl:'log₁₀ power'});

function coordOptions(){
  const M=S.M,o=[];
  M.vars.forEach((v,i)=>o.push({id:`c${i}`,label:`${v}(t)`,get:s=>s.x[i]}));
  M.groups.forEach((g,k)=>M.vars.forEach((v,i)=>{if(M.refs.some(r=>r.g===k&&r.v===i)||M.n===1) o.push({id:`d${k}_${i}`,label:`${v}(t−${g.label})`,get:s=>s.xd[k][i]});}));
  return o;
}
function fillSelects(){
  const M=S.M,opts=coordOptions();
  const keep=(sel,html,def)=>{const el=$(sel),old=el.value;el.innerHTML=html;el.value=[...el.options].some(o=>o.value===old)?old:def;};
  const co=opts.map(o=>`<option value="${o.id}">${esc(o.label)}</option>`).join('');
  keep('#phx',co,'c0');keep('#phy',co,M.n>1?'c1':(opts[1]?opts[1].id:'c0'));
  const vo=M.vars.map((v,i)=>`<option value="${i}">${esc(v)}</option>`).join('');
  keep('#e3v',vo,'0');keep('#bfV',vo,'0');keep('#psV',vo,'0');
  const po=M.params.map((p,j)=>`<option value="${j}">${esc(p)}${M.isDelay[j]?' (delay)':''}</option>`).join('');
  for(const s of ['#scP','#chX','#chY','#bfP']) keep(s,po,'0');
}
function renderSeries(){
  const sim=S.sim,M=S.M;if(!sim) return;
  const ser=[];
  M.vars.forEach((v,i)=>{const c=SER[i%SER.length];if(sim.ht.length) ser.push({type:'line',x:sim.ht,y:sim.hx[i],c,dash:[4,4],a:0.7});ser.push({type:'line',x:sim.t,y:sim.x[i],c,label:v,w:1.6});});
  if(sim.ht.length) ser.push({type:'vline',v:0,c:'mute',dash:[2,3],w:1,label:'history | solution',nob:true});
  pTs.set({ser});
  $('#ts-cap').textContent=(S.cls?S.cls.text:'')+(sim.h<S.h?` Step reduced to h = ${fmt(sim.h)} (the smallest delay).`:'');
  const opts=coordOptions(),ox=opts.find(o=>o.id===$('#phx').value)||opts[0],oy=opts.find(o=>o.id===$('#phy').value)||opts[0];
  const fr=+$('#trans').value,i0=Math.floor(sim.t.length*fr),X=ox.get(sim).slice(i0),Y=oy.get(sim).slice(i0);
  const ps=[{type:'line',x:X,y:Y,c:'acc',w:1.3}];
  const e=curEq();
  if(e){const val=id=>{const m=id.match(/^[cd](?:\d+_)?(\d+)$/);return e.x[+m[1]];};ps.push({type:'mark',x:[val(ox.id)],y:[val(oy.id)],c:'blue',r:5,labels:['x*']});}
  pPh.set({ser:ps,xl:ox.label,yl:oy.label});
  const vi=+$('#e3v').value||0;let lag=+$('#e3l').value;
  if(!(lag>0)) lag=M.groups.length?Math.max(sim.tau[0],sim.dt):1;
  const sh=Math.max(1,Math.round(lag/sim.dt)),y=sim.x[vi],a=[],b=[],c=[];
  for(let i=Math.max(i0,2*sh);i<y.length;i++){a.push(y[i]);b.push(y[i-sh]);c.push(y[i-2*sh]);}
  const vn=M.vars[vi],ll=fmt(sh*sim.dt,3);
  p3.set({x:a,y:b,z:c,lx:`${vn}(t)`,ly:`${vn}(t−${ll})`,lz:`${vn}(t−${2*sh*sim.dt>=1000?'2·'+ll:fmt(2*sh*sim.dt,3)})`,msg:'Run is too short for this lag'});
}
function renderSpec(){
  const e=curEq(),tb=$('#roots-t');
  if(!e){pRoots.set({ser:[],msg:S.M&&S.M.usesT?'Non-autonomous system':'No equilibrium selected'});tb.innerHTML='';return;}
  const R=e.roots.slice(0,60),ok=R.filter(r=>r.ok),raw=R.filter(r=>!r.ok);
  const lead=R.slice(0,14);
  let im=Math.max(1,...lead.map(r=>Math.abs(r.im)))*1.25,reMin=Math.min(...lead.map(r=>r.re)),reMax=Math.max(0,...lead.map(r=>r.re));
  const pad=(reMax-reMin)*0.15+0.1;
  pRoots.set({xr:[reMin-pad,reMax+pad],yr:[-im,im],ser:[
    {type:'vline',v:0,c:'acc',w:1.5,label:'stability boundary'},{type:'hline',v:0,c:'line',w:1},
    {type:'mark',x:raw.map(r=>r.re),y:raw.map(r=>r.im),c:'mute',r:3.5,hollow:true},
    {type:'mark',x:ok.map(r=>r.re),y:ok.map(r=>r.im),c:'blue',r:4.5},
    {type:'mark',x:ok.filter(r=>r.re>=0).map(r=>r.re),y:ok.filter(r=>r.re>=0).map(r=>r.im),c:'acc',r:5}]});
  const rows=R.filter(r=>r.im>=0).slice(0,10);
  tb.innerHTML='<tr><th>Re λ</th><th>Im λ = ω</th><th>2π/ω</th><th>refined</th></tr>'+rows.map(r=>`<tr><td style="color:${r.re>=0?'var(--acc)':'inherit'}">${fmt(r.re,6)}</td><td>${fmt(r.im,6)}</td><td>${r.im>1e-9?fmt(2*Math.PI/r.im,5):'—'}</td><td>${r.ok?'yes':'no'}</td></tr>`).join('');
}

/* ---------- main update ---------- */
let pend=0;
function schedule(){if(pend) return;pend=requestAnimationFrame(()=>{pend=0;update();});}
function update(){
  const M=S.M;if(!M) return;
  showErr('');
  try{S.sim=simulate(M,S.P,S.h,S.T);S.cls=classify(S.sim);}catch(e){S.sim=null;S.cls=null;showErr(e.message);}
  try{findEquilibria();}catch(e){S.eqs=[];showErr(e.message);}
  renderEqPanel();renderRO();renderSeries();renderSpec();
}

/* ---------- apply model / presets ---------- */
function apply(){
  let M;
  try{M=buildModel($('#eq').value,$('#par').value,$('#hist').value);}catch(e){showErr(e.message);return false;}
  S.M=M;S.P=Float64Array.from(M.pv);S.eqRef=null;S.eqs0=null;S.sim=null;
  S.h=+$('#h').value||0.01;S.T=+$('#T').value||100;
  buildSliders();fillSelects();update();
  if(M.defHist.some(Boolean)) showErr(`No history given for ${M.vars.filter((_,i)=>M.defHist[i]).join(', ')}; using the constant 0.1.`);
  save();return true;
}
function setTabDefaults(p){
  const M=S.M,ix=n=>Math.max(0,M.params.indexOf(n)),tm=()=>M.groups.length?Math.max(...M.groups.map(g=>g.tau(S.P))):1;
  if(p.chart){$('#chX').value=ix(p.chart.x);$('#chY').value=ix(p.chart.y);[$('#chX0').value,$('#chX1').value]=p.chart.xr;[$('#chY0').value,$('#chY1').value]=p.chart.yr;}
  if(p.scan){$('#scP').value=ix(p.scan.p);[$('#scA').value,$('#scB').value]=p.scan.r;}
  if(p.bif){$('#bfP').value=ix(p.bif.p);[$('#bfA').value,$('#bfB').value]=p.bif.r;$('#bfK').value=p.bif.K;$('#bfV').value=Math.max(0,M.vars.indexOf(p.bif.v));$('#bfTr').value=p.bif.tr;$('#bfRec').value=p.bif.rec;}
  if(p.ly){$('#lyK').value=Math.min(p.ly.k,8);$('#lyTr').value=p.ly.tr;$('#lyT').value=p.ly.T;$('#lyR').value=p.ly.R;}
  $('#psT').value=p.ps||Math.max(500,S.T);
  $('#e3l').value=+tm().toPrecision(4);
  $('#ly-res').innerHTML='';$('#ps-res').textContent='';$('#sc-res').textContent='';$('#ch-res').textContent='';$('#bf-res').textContent='';$('#bf-l').hidden=true;
  for(const pl of [pScan,pLoc,pChart,pBif,pLy,pPs]) pl.set({ser:[],msg:'Press the orange button to compute'});
}
function genericDefaults(){
  const M=S.M,j=Math.max(0,M.isDelay.indexOf(true)),k=M.params.length>1?(j===0?1:0):j;
  const p={chart:{x:M.params[j],xr:M.pr[j],y:M.params[k],yr:M.pr[k]},scan:{p:M.params[j],r:M.pr[j]},bif:{p:M.params[j],r:M.pr[j],K:120,v:M.vars[0],tr:Math.max(200,S.T/2),rec:Math.max(100,S.T/4)},ly:{k:Math.min(3,M.n+1),tr:Math.max(200,S.T/2),T:Math.max(2000,S.T*5),R:1},ps:S.T};
  if(M.params.length) setTabDefaults(p);
}
function loadPreset(id){
  const p=PRESETS.find(q=>q.id===id)||PRESETS[0];S.preset=p;
  $('#preset').value=p.id;$('#pnote').innerHTML=p.note;
  $('#eq').value=p.eq;$('#par').value=p.par;$('#hist').value=p.hist;$('#h').value=p.h;$('#T').value=p.T;
  if(apply()) setTabDefaults(p);
}
function save(){try{localStorage.setItem('tdlab.v1',JSON.stringify({preset:S.preset&&S.preset.id,eq:$('#eq').value,par:$('#par').value,hist:$('#hist').value,h:$('#h').value,T:$('#T').value}));}catch(e){}}

/* ---------- spectrum: margin scan ---------- */
function eqNear(M,P,guess){let x=guess?newton(M,P,guess):null;if(!x) for(const s of S.eqs0||[]){x=newton(M,P,s);if(x) break;}return x;}
async function runScan(me){
  const M=S.M;if(M.usesT) throw new Error('Margin scans need an autonomous system.');
  const e=curEq();if(!e) throw new Error('No equilibrium to follow.');
  const j=+$('#scP').value,a=+$('#scA').value,b=+$('#scB').value,K=Math.max(10,Math.min(2000,+$('#scK').value||200)),N=+$('#specN').value||40;
  if(!(b!==a)) throw new Error('Choose a scan range with From ≠ To.');
  const P=S.P.slice(),ps=Array.from({length:K},(_,i)=>a+(b-a)*i/(K-1)),al=new Array(K).fill(NaN),top=new Array(K),eqx=new Array(K);
  const cur=S.P[j];let i0=0,bd=Infinity;ps.forEach((p,i)=>{if(Math.abs(p-cur)<bd){bd=Math.abs(p-cur);i0=i;}});
  const at=(p,guess)=>{P[j]=p;if(M.groups.some(g=>g.tau(P)<-1e-12)) return null;const x=eqNear(M,P,guess);if(!x) return null;const L=linearize(M,P,x);const r=spectrum(L,N,6);return {x,r,al:r[0].re};};
  let done=0;
  for(const dir of [1,-1]){
    let guess=e.x;
    for(let i=dir>0?i0:i0-1;i>=0&&i<K;i+=dir){
      const o=at(ps[i],guess);
      if(o){al[i]=o.al;top[i]=o.r.filter(r=>r.ok).slice(0,6);eqx[i]=o.x;guess=o.x;}
      done++;await tick(me,done/K);
    }
  }
  const cr=[];
  for(let i=0;i+1<K;i++){
    if(!isFinite(al[i])||!isFinite(al[i+1])||Math.sign(al[i])===Math.sign(al[i+1])) continue;
    let lo=ps[i],hi=ps[i+1],flo=al[i],g=eqx[i],o=null;
    for(let it=0;it<30;it++){const mid=(lo+hi)/2;o=at(mid,g);if(!o) break;g=o.x;if(Math.sign(o.al)===Math.sign(flo)){lo=mid;flo=o.al;}else hi=mid;if(Math.abs(hi-lo)<1e-9*(1+Math.abs(hi))) break;}
    const pm=(lo+hi)/2;o=at(pm,g);const w=o?Math.abs(o.r[0].im):NaN;
    cr.push({p:pm,w,dest:al[i+1]>al[i]===(ps[i+1]>ps[i])});
  }
  const pn=M.params[j];
  pScan.set({xl:pn,ser:[{type:'hline',v:0,c:'acc',w:1.2},{type:'line',x:ps,y:al,c:'ink',w:1.8},{type:'vline',v:cur,c:'blue',dash:[4,4],w:1.2,label:'current'},
    {type:'mark',x:cr.map(c=>c.p),y:cr.map(()=>0),c:'acc',r:5,labels:cr.map(c=>c.w>1e-6?'Hopf':'real')}]});
  const lx=[],ly=[],lc=[],c0=rgbOf(PAL.blue),c1=rgbOf(PAL.acc);
  top.forEach((r,i)=>{if(!r) return;const c=`rgb(${mix(c0,c1,i/(K-1)).join(',')})`;for(const z of r){lx.push(z.re);ly.push(z.im);lc.push(c);}});
  pLoc.set({ser:[{type:'vline',v:0,c:'acc',w:1.2},{type:'pts',x:lx,y:ly,cs:lc,r:2.6}]});
  const txt=[];
  if(!cr.length) txt.push(`No stability change for ${pn} in [${fmt(Math.min(a,b))}, ${fmt(Math.max(a,b))}]. The equilibrium is ${al[i0]<0?'stable':'unstable'} throughout.`);
  else{
    txt.push(`${cr.length} stability change${cr.length>1?'s':''} (rightmost root crossing the imaginary axis): `+cr.map(c=>`${pn} = ${fmt(c.p,6)} (${c.w>1e-6?`Hopf, ω = ${fmt(c.w,5)}, period ${fmt(2*Math.PI/c.w,4)}`:'real root, ω = 0'})`).join('; ')+'.');
    const up=cr.filter(c=>c.p>cur).sort((p,q)=>p.p-q.p)[0],dn=cr.filter(c=>c.p<cur).sort((p,q)=>q.p-p.p)[0],lbl=M.isDelay[j]?'Delay margin':'Stability margin';
    if(isFinite(al[i0])){const st=al[i0]<0;txt.push(`At ${pn} = ${fmt(cur)} the equilibrium is ${st?'stable':'unstable'}. `+(st?`${lbl}: it stays stable for ${up?`an increase of up to ${fmt(up.p-cur,5)}`:'any increase in range'} and ${dn?`a decrease of up to ${fmt(cur-dn.p,5)}`:'any decrease in range'}.`:`Nearest boundary: `+[up?`${fmt(up.p-cur,5)} above`:'',dn?`${fmt(cur-dn.p,5)} below`:''].filter(Boolean).join(', ')+'.'));}
  }
  $('#sc-res').textContent=txt.join(' ');
}

/* ---------- stability chart ---------- */
let CH=null;
function chartHover(x,y){if(!CH) return '';const i=Math.floor((x-CH.x0)/(CH.x1-CH.x0)*CH.nx),j=Math.floor((y-CH.y0)/(CH.y1-CH.y0)*CH.ny);if(i<0||j<0||i>=CH.nx||j>=CH.ny) return '';const v=CH.v[j*CH.nx+i];return isFinite(v)?`Re λ ${fmt(v)}, ω ${fmt(CH.w[j*CH.nx+i])}`:'no equilibrium';}
function chartClick(x,y){if(!CH) return;S.P[CH.jx]=x;S.P[CH.jy]=y;syncSlider(CH.jx);syncSlider(CH.jy);setParam(CH.jx,x,true);setParam(CH.jy,y,true);drawChart();}
function drawChart(){
  if(!CH) return;
  const {nx,ny,v}=CH,img=new Uint8ClampedArray(nx*ny*4),neg=rgbOf(PAL.blue),pos=rgbOf(PAL.acc),mid=rgbOf(PAL.panel),nan=rgbOf(PAL.line);
  const fin=Array.from(v).filter(isFinite).map(Math.abs).sort((a,b)=>a-b),sc=fin.length?(fin[Math.floor(fin.length*0.95)]||fin[fin.length-1]||1):1;
  for(let j=0;j<ny;j++) for(let i=0;i<nx;i++){
    const a=v[j*nx+i],o=((ny-1-j)*nx+i)*4;let c;
    if(!isFinite(a)) c=nan;else{const t=Math.max(-1,Math.min(1,a/sc));c=mix(mid,t<0?neg:pos,0.15+0.85*Math.sqrt(Math.abs(t)));}
    img[o]=c[0];img[o+1]=c[1];img[o+2]=c[2];img[o+3]=255;
  }
  const segs=[],dx=(CH.x1-CH.x0)/nx,dy=(CH.y1-CH.y0)/ny,cx=i=>CH.x0+(i+0.5)*dx,cy=j=>CH.y0+(j+0.5)*dy;
  for(let j=0;j+1<ny;j++) for(let i=0;i+1<nx;i++){
    const a=v[j*nx+i],b=v[j*nx+i+1],c=v[(j+1)*nx+i+1],d=v[(j+1)*nx+i];
    if(![a,b,c,d].every(isFinite)) continue;
    const pts=[],ed=(v1,v2,x1,y1,x2,y2)=>{if((v1<0)!==(v2<0)){const t=v1/(v1-v2);pts.push(x1+t*(x2-x1),y1+t*(y2-y1));}};
    ed(a,b,cx(i),cy(j),cx(i+1),cy(j));ed(b,c,cx(i+1),cy(j),cx(i+1),cy(j+1));ed(d,c,cx(i),cy(j+1),cx(i+1),cy(j+1));ed(a,d,cx(i),cy(j),cx(i),cy(j+1));
    if(pts.length>=4) segs.push(pts[0],pts[1],pts[2],pts[3]);
    if(pts.length===8) segs.push(pts[4],pts[5],pts[6],pts[7]);
  }
  pChart.set({keep:true,xl:S.M.params[CH.jx],yl:S.M.params[CH.jy],xr:[CH.x0,CH.x1],yr:[CH.y0,CH.y1],ser:[
    {type:'heat',nx,ny,x0:CH.x0,x1:CH.x1,y0:CH.y0,y1:CH.y1,rgba:img},{type:'seg',s:segs,c:'ink',w:2},
    {type:'mark',x:[S.P[CH.jx]],y:[S.P[CH.jy]],c:'ink',r:7,shape:'plus'}]});
}
async function runChart(me){
  const M=S.M;if(M.usesT) throw new Error('Stability charts need an autonomous system.');
  const e=curEq();if(!e) throw new Error('No equilibrium to follow.');
  const jx=+$('#chX').value,jy=+$('#chY').value;
  if(jx===jy) throw new Error('Choose two different parameters.');
  const x0=+$('#chX0').value,x1=+$('#chX1').value,y0=+$('#chY0').value,y1=+$('#chY1').value,R=+$('#chR').value||50,N=+$('#chN').value||24;
  if(!(x1>x0&&y1>y0)) throw new Error('Each range needs From < To.');
  const ny=Math.max(10,Math.round(R*0.75)),nx=R;
  CH={jx,jy,x0,x1,y0,y1,nx,ny,v:new Float64Array(nx*ny).fill(NaN),w:new Float64Array(nx*ny).fill(NaN)};
  pChart.view=null;
  const P=S.P.slice();let rowGuess=e.x,last=performance.now(),cnt=0,unst=0;
  for(let j=0;j<ny;j++){
    let guess=rowGuess;
    const order=j%2?[...Array(nx).keys()].reverse():[...Array(nx).keys()];
    for(const i of order){
      P[jx]=x0+(i+0.5)*(x1-x0)/nx;P[jy]=y0+(j+0.5)*(y1-y0)/ny;
      if(!M.groups.some(g=>g.tau(P)<-1e-12)){
        let x=eqNear(M,P,guess);
        if(x){const r=spectrum(linearize(M,P,x),N,2);CH.v[j*nx+i]=r[0].re;CH.w[j*nx+i]=Math.abs(r[0].im);guess=x;if(r[0].re>0) unst++;}
      }
      if(i===order[0]&&guess) rowGuess=guess;
      cnt++;await tick(me,cnt/(nx*ny));
      if(performance.now()-last>250){drawChart();last=performance.now();}
    }
  }
  drawChart();
  const fin=Array.from(CH.v).filter(isFinite).length;
  $('#ch-res').textContent=`${fin} of ${nx*ny} cells computed; ${fmt(100*(fin-unst)/Math.max(1,fin),3)}% stable. Hover to read Re λ; click to move the parameters there.`;
}

/* ---------- Lyapunov ---------- */
async function lyap(base,k,T,Tr,me,onStep,onProg){
  const n=base.n,NN=base.L*n,h=base.h;
  let sc=0;for(let i=0;i<n;i++) sc+=base.x[i]**2;
  const del=1e-8*(1+Math.sqrt(sc/n)),rng=lcg(12345);
  const V=Array.from({length:k},()=>{const X=new Float64Array(NN),F=new Float64Array(NN),x=new Float64Array(n);for(let i=0;i<NN;i++) X[i]=rng()-0.5;for(let i=0;i<n;i++) x[i]=rng()-0.5;return {X,F,x};});
  const dot=(a,b)=>{let s=0;for(let i=0;i<NN;i++) s+=a.X[i]*b.X[i];s*=h;for(let i=0;i<n;i++) s+=a.x[i]*b.x[i];return s;};
  const sub=(a,c,b)=>{for(let i=0;i<NN;i++){a.X[i]-=c*b.X[i];a.F[i]-=c*b.F[i];}for(let i=0;i<n;i++) a.x[i]-=c*b.x[i];};
  const scl=(a,c)=>{for(let i=0;i<NN;i++){a.X[i]*=c;a.F[i]*=c;}for(let i=0;i<n;i++) a.x[i]*=c;};
  const gs=()=>{const r=[];for(let j=0;j<k;j++){for(let i=0;i<j;i++) sub(V[j],dot(V[j],V[i]),V[i]);const q=Math.sqrt(dot(V[j],V[j]));r.push(q);if(q>0) scl(V[j],1/q);}return r;};
  gs();
  const cp=Array.from({length:k},()=>base.clone());
  const load=()=>cp.forEach((c,j)=>{for(let i=0;i<NN;i++){c.X[i]=base.X[i]+del*V[j].X[i];c.F[i]=base.F[i]+del*V[j].F[i];}for(let i=0;i<n;i++) c.x[i]=base.x[i]+del*V[j].x[i];c.k=base.k;c.t=base.t;});
  const grab=()=>cp.forEach((c,j)=>{for(let i=0;i<NN;i++){V[j].X[i]=(c.X[i]-base.X[i])/del;V[j].F[i]=(c.F[i]-base.F[i])/del;}for(let i=0;i<n;i++) V[j].x[i]=(c.x[i]-base.x[i])/del;});
  load();
  const m=Math.max(1,Math.round(Tr/h)),total=Math.max(m,Math.ceil(T/h)),sums=new Float64Array(k),ht=[],hl=Array.from({length:k},()=>[]);let tAcc=0;
  for(let s=1;s<=total;s++){
    base.step();for(const c of cp) c.step();
    if(onStep) onStep(base);
    if(base.bad) throw new Error('The trajectory diverged, so Lyapunov exponents are undefined.');
    if(s%m===0){
      grab();const r=gs();
      for(let j=0;j<k;j++) sums[j]+=Math.log(Math.max(r[j],1e-300));
      tAcc=s*h;load();ht.push(tAcc);for(let j=0;j<k;j++) hl[j].push(sums[j]/tAcc);
      if(onProg) onProg(s/total,ht,hl);
    }
    if((s&511)===0) await tick(me,s/total);
  }
  return {lam:Array.from(sums,v=>v/(tAcc||1)),ht,hl};
}
async function runLyap(me){
  const M=S.M,P=S.P.slice(),k=Math.max(1,Math.min(8,+$('#lyK').value||3));
  const base=new DDE(M,P,S.h,modelHist(M,P));
  const tr=Math.max(+$('#lyTr').value||0,2*base.tmax+1),T=+$('#lyT').value||1000,Tr=Math.max(+$('#lyR').value||1,base.h);
  const st=Math.ceil(tr/base.h);
  for(let s=1;s<=st;s++){base.step();if(base.bad) throw new Error('The trajectory diverged during the transient.');if((s&1023)===0) await tick(me,0.1*s/st);}
  let lastDraw=0;
  const drawConv=(ht,hl)=>pLy.set({ser:[{type:'hline',v:0,c:'mute',dash:[3,3],w:1},...hl.map((a,j)=>({type:'line',x:ht,y:a,c:SER[j%SER.length],label:`λ${j+1}`}))]});
  const res=await lyap(base,k,T,Tr,me,null,(f,ht,hl)=>{if(performance.now()-lastDraw>300){lastDraw=performance.now();drawConv(ht,hl);$('#jobb').style.width=(10+90*f).toFixed(1)+'%';}});
  drawConv(res.ht,res.hl);
  const L=res.lam,tol=Math.max(3/T,1e-3*Math.max(1,...L.map(Math.abs))),Lk=L.map(v=>Math.abs(v)<tol?0:v);let sum=0,jj=0;
  for(let j=0;j<Lk.length;j++){if(sum+Lk[j]>=0){sum+=Lk[j];jj=j+1;}else break;}
  const ky=jj===0?0:(jj<Lk.length?jj+sum/Math.abs(Lk[jj]):NaN);
  let verdict;
  if(L[0]>tol) verdict=`λ₁ &gt; 0: sensitive dependence on initial history, i.e. <b>chaos</b>${L.length>1&&L[1]>tol?' (two positive exponents: hyperchaos)':''}.`;
  else if(L[0]>-tol) verdict=`λ₁ ≈ 0: a <b>periodic</b> (or quasi-periodic, if λ₂ ≈ 0 too) attractor.`;
  else verdict=`λ₁ &lt; 0: a <b>stable equilibrium</b>. Compare with the rightmost root's real part, ${curEq()?fmt(curEq().roots[0].re):'—'}.`;
  $('#ly-res').innerHTML=`<div class="big">${L.map((v,j)=>`<div><b>λ<sub>${j+1}</sub></b><span style="color:${v>tol?'var(--acc)':'inherit'}">${fmt(v,4)}</span></div>`).join('')}<div><b>Kaplan–Yorke dimension</b><span>${isFinite(ky)?fmt(ky,3):`> ${L.length}`}</span></div></div><p class="msg">${verdict} Values near zero are within the estimation error, about ±${fmt(tol,2)} for this run length.</p>`;
}
async function runPS(me){
  const M=S.M,P=S.P.slice(),vi=+$('#psV').value||0,base=new DDE(M,P,S.h,modelHist(M,P));
  const tr=Math.max(+$('#lyTr').value||0,2*base.tmax+1),T=+$('#psT').value||1000,st=Math.ceil(tr/base.h),rs=Math.ceil(T/base.h),every=Math.max(1,Math.ceil(rs/32768));
  for(let s=1;s<=st;s++){base.step();if(base.bad) throw new Error('The trajectory diverged.');if((s&1023)===0) await tick(me,0.3*s/st);}
  const y=[];
  for(let s=1;s<=rs;s++){base.step();if(base.bad) throw new Error('The trajectory diverged.');if(s%every===0) y.push(base.x[vi]);if((s&1023)===0) await tick(me,0.3+0.6*s/rs);}
  let n=1;while(n*2<=y.length) n*=2;
  if(n<64) throw new Error('Record length too short for a spectrum.');
  const dt=base.h*every,re=new Float64Array(n),im=new Float64Array(n);
  const seg=y.slice(y.length-n),mean=seg.reduce((s,v)=>s+v,0)/n;
  for(let i=0;i<n;i++) re[i]=(seg[i]-mean)*(0.5-0.5*Math.cos(2*Math.PI*i/(n-1)));
  fft(re,im);
  const fx=[],fy=[];let best=1,bp=-Infinity,pmax=-Infinity;
  for(let k=1;k<n/2;k++){const p=re[k]*re[k]+im[k]*im[k];const lp=Math.log10(p+1e-300);fx.push(k/(n*dt));fy.push(lp);if(lp>bp){bp=lp;best=k;}if(lp>pmax) pmax=lp;}
  for(let i=0;i<fy.length;i++) if(fy[i]<pmax-14) fy[i]=pmax-14;
  const f0=best/(n*dt),e=curEq(),fh=e&&e.roots[0]&&Math.abs(e.roots[0].im)>1e-8?Math.abs(e.roots[0].im)/(2*Math.PI):null;
  const xmax=Math.min(fx[fx.length-1],Math.max(8*f0,fh?3*fh:0,fx[Math.min(fx.length-1,20)]));
  const ser=[{type:'line',x:fx,y:fy,c:'ink',w:1.3},{type:'vline',v:f0,c:'acc',w:1.2,label:`peak ${fmt(f0,4)}`}];
  if(fh) ser.push({type:'vline',v:fh,c:'blue',dash:[5,4],w:1.3,label:`ω/2π = ${fmt(fh,4)}`,ly:18});
  pPs.set({ser,xr:[0,xmax]});
  const amp=Math.max(...seg)-Math.min(...seg);
  $('#ps-res').textContent=amp<1e-8?'The signal is constant (an equilibrium), so the spectrum is only numerical noise.':`Dominant frequency ${fmt(f0,5)} (period ${fmt(1/f0,5)}), resolution ±${fmt(1/(n*dt),2)}, from ${n} samples at Δt = ${fmt(dt,3)}.`+(fh?` The rightmost root predicts ω/2π = ${fmt(fh,5)} near the Hopf point.`:'');
}
function fft(re,im){
  const n=re.length;
  for(let i=1,j=0;i<n;i++){let bit=n>>1;for(;j&bit;bit>>=1) j^=bit;j^=bit;if(i<j){let t=re[i];re[i]=re[j];re[j]=t;t=im[i];im[i]=im[j];im[j]=t;}}
  for(let len=2;len<=n;len<<=1){
    const ang=-2*Math.PI/len,wr=Math.cos(ang),wi=Math.sin(ang),hl=len>>1;
    for(let i=0;i<n;i+=len){let cr=1,ci=0;for(let k=0;k<hl;k++){const a=i+k,b=a+hl,vr=re[b]*cr-im[b]*ci,vi=re[b]*ci+im[b]*cr;re[b]=re[a]-vr;im[b]=im[a]-vi;re[a]+=vr;im[a]+=vi;const t=cr*wr-ci*wi;ci=cr*wi+ci*wr;cr=t;}}
  }
}

/* ---------- bifurcation ---------- */
let BF=null;
function bifClick(x){if(!BF) return;S.P[BF.j]=x;syncSlider(BF.j);setParam(BF.j,x,true);drawBif();}
function drawBif(){
  if(!BF) return;
  const ser=[{type:'pts',x:BF.px,y:BF.py,c:'ink',r:1.7,a:0.75}];
  if(BF.eqp.length){
    const ys=[],yu=[];
    for(let i=0;i<BF.eqp.length;i++){const s=BF.eqs[i];ys.push(s===1?BF.eqv[i]:NaN);yu.push(s===0?BF.eqv[i]:NaN);if(i>0&&BF.eqs[i]!==BF.eqs[i-1]&&BF.eqs[i]>=0&&BF.eqs[i-1]>=0){if(s===1) yu[i]=BF.eqv[i];else ys[i]=BF.eqv[i];}}
    ser.unshift({type:'line',x:BF.eqp,y:yu,c:'gray',dash:[5,4],w:1.6},{type:'line',x:BF.eqp,y:ys,c:'blue',w:2.2});
    const hx=[],hy=[],hl=[];
    for(let i=1;i<BF.eqp.length;i++) if(BF.eqs[i]>=0&&BF.eqs[i-1]>=0&&BF.eqs[i]!==BF.eqs[i-1]){hx.push((BF.eqp[i]+BF.eqp[i-1])/2);hy.push((BF.eqv[i]+BF.eqv[i-1])/2);hl.push(BF.eqw[i]>1e-6||BF.eqw[i-1]>1e-6?'Hopf':'real crossing');}
    ser.push({type:'mark',x:hx,y:hy,c:'acc',r:5,labels:hl});
  }
  ser.push({type:'vline',v:S.P[BF.j],c:'acc',dash:[4,4],w:1.2,label:'current',nob:true});
  const xr=[Math.min(BF.a,BF.b),Math.max(BF.a,BF.b)];
  pBif.set({keep:true,xr,ser,xl:S.M.params[BF.j],yl:`${BF.mode==='both'?'extrema':BF.mode==='min'?'minima':'maxima'} of ${S.M.vars[BF.vi]}`});
  if(BF.lle){$('#bf-l').hidden=false;const sa=BF.ll.map(Math.abs).sort((p,q)=>p-q),q75=sa[Math.floor(sa.length*0.75)]||1,mx=Math.max(0,...BF.ll),mn=Math.min(...BF.ll);pBifL.set({keep:true,xr,yr:sa.length?[Math.max(mn,-4*q75-1e-9),mx+0.3*q75+1e-9]:undefined,xl:S.M.params[BF.j],ser:[{type:'hline',v:0,c:'acc',w:1.2},{type:'line',x:BF.lp,y:BF.ll,c:'ink',w:1.6},{type:'pts',x:BF.lp,y:BF.ll,c:'ink',r:3}]});}
}
async function runBif(me){
  const M=S.M,j=+$('#bfP').value,a=+$('#bfA').value,b=+$('#bfB').value,K=Math.max(5,Math.min(1000,+$('#bfK').value||150)),vi=+$('#bfV').value||0;
  const Ttr=+$('#bfTr').value||200,Trec=+$('#bfRec').value||100,mode=$('#bfE').value,warm=$('#bfW').checked,doEq=$('#bfEq').checked&&!M.usesT,doL=$('#bfL').checked;
  if(a===b) throw new Error('Choose a range with From ≠ To.');
  BF={j,a,b,vi,mode,px:[],py:[],eqp:[],eqv:[],eqs:[],eqw:[],lle:doL,lp:[],ll:[]};
  pBif.view=null;pBifL.view=null;$('#bf-l').hidden=!doL;
  const P=S.P.slice(),N=Math.min(+$('#specN').value||40,30);
  let snap=null,eqG=curEq()?curEq().x:null,last=performance.now(),div=0;
  for(let i=0;i<K;i++){
    const p=a+(b-a)*i/(K-1);P[j]=p;
    await tick(me,i/K);
    if(doEq){const x=eqNear(M,P,eqG);if(x){eqG=x;const r=spectrum(linearize(M,P,x),N,2);BF.eqp.push(p);BF.eqv.push(x[vi]);BF.eqs.push(r[0].re<0?1:0);BF.eqw.push(Math.abs(r[0].im));}else{BF.eqp.push(p);BF.eqv.push(NaN);BF.eqs.push(-1);BF.eqw.push(0);}}
    let D;
    try{D=new DDE(M,P.slice(),S.h,warm&&snap?snapHist(snap):modelHist(M,P.slice()));}catch(e){continue;}
    const tr=Math.max(Ttr,2*D.tmax),st=Math.ceil(tr/D.h);
    for(let s=1;s<=st&&!D.bad;s++){D.step();if((s&2047)===0) await tick(me,(i+0.5*s/st)/K);}
    if(D.bad){div++;snap=null;continue;}
    let y0=D.x[vi],y1=NaN,cntP=0,lo=Infinity,hi=-Infinity;const ext=[];
    const onStep=B=>{const y2=B.x[vi];if(y2<lo)lo=y2;if(y2>hi)hi=y2;
      if(isFinite(y1)&&cntP<400){const isMax=y1>y0&&y1>=y2,isMin=y1<y0&&y1<=y2;
        if((isMax&&mode!=='min')||(isMin&&mode!=='max')){const d=y0-2*y1+y2;ext.push(d!==0?y1-(y2-y0)*(y2-y0)/(8*d):y1);cntP++;}}
      y0=y1;y1=y2;};
    y1=y0;y0=NaN;
    if(doL){
      try{const r=await lyap(D,1,Trec,Math.max(1,D.tmax),me,onStep,null);BF.lp.push(p);BF.ll.push(r.lam[0]);}catch(e){if(e===CANCEL) throw e;}
    }else{
      const rs=Math.ceil(Trec/D.h);
      for(let s=1;s<=rs&&!D.bad;s++){D.step();onStep(D);if((s&2047)===0) await tick(me,(i+0.5+0.5*s/rs)/K);}
    }
    if(D.bad){div++;snap=null;continue;}
    const atEq=hi-lo<1e-6*(1+Math.abs(hi))||!ext.length;
    if(atEq){BF.px.push(p);BF.py.push(D.x[vi]);}
    else for(const v of ext){BF.px.push(p);BF.py.push(v);}
    snap=D.snapshot();
    if(atEq) for(let m=0;m<snap.cnt;m++) for(let q=0;q<snap.n;q++){const o=m*snap.n+q;snap.X[o]+=1e-3*(1+Math.abs(snap.X[o]))*Math.sin(0.37*m+1.3*q+1);}
    if(performance.now()-last>200){drawBif();last=performance.now();}
  }
  drawBif();
  $('#bf-res').textContent=`${K} parameter values, ${BF.px.length} points.`+(div?` ${div} runs diverged and are left blank.`:'')+' Click the diagram to set the parameter and see that time series.';
}

/* ---------- wiring ---------- */
$('#preset').innerHTML=PRESETS.map(p=>`<option value="${p.id}">${esc(p.name)}</option>`).join('')+'<option value="custom">Custom (my own equations)</option>';
$('#preset').addEventListener('change',()=>{const v=$('#preset').value;if(v==='custom'){$('#pnote').innerHTML='<p>Edit the equations, parameters and history, then press Apply model. Delayed values are written x(t-tau), with tau declared under Parameters. Several equations and several delays are allowed.</p>';S.preset={id:'custom'};save();return;}loadPreset(v);});
$('#apply').addEventListener('click',()=>{if(apply()&&S.preset.id!=='custom'&&S.preset.eq!==$('#eq').value){$('#preset').value='custom';S.preset={id:'custom'};}if(S.preset.id==='custom') genericDefaults();});
for(const id of ['#eq','#par','#hist','#h','#T']) $(id).addEventListener('keydown',e=>{if(e.key==='Enter'&&(e.ctrlKey||e.metaKey)){e.preventDefault();$('#apply').click();}});
for(const id of ['#h','#T']) $(id).addEventListener('change',()=>{S.h=+$('#h').value||S.h;S.T=+$('#T').value||S.T;update();save();});
for(const id of ['#phx','#phy','#trans','#e3v','#e3l']) $(id).addEventListener('change',renderSeries);
$('#specN').addEventListener('change',()=>{findEquilibria();renderEqPanel();renderRO();renderSpec();});
$('#eqlist').addEventListener('click',e=>{const b=e.target.closest('.eqrow');if(!b) return;S.eqIdx=+b.dataset.i;S.eqRef=Array.from(curEq().x);renderEqPanel();renderRO();renderSeries();renderSpec();});
$('#jobx').addEventListener('click',()=>{if(job) job.cancel=true;});
$('#scGo').addEventListener('click',()=>runJob('Scanning stability margin',runScan));
$('#chGo').addEventListener('click',()=>runJob('Computing stability chart',runChart));
$('#bfGo').addEventListener('click',()=>runJob('Computing bifurcation diagram',runBif));
$('#lyGo').addEventListener('click',()=>runJob('Computing Lyapunov exponents',runLyap));
$('#psGo').addEventListener('click',()=>runJob('Computing power spectrum',runPS));
for(const id of ['#scP','#bfP']) $(id).addEventListener('change',e=>{const j=+e.target.value,[lo,hi]=S.M.pr[j];if(id==='#scP'){$('#scA').value=lo;$('#scB').value=hi;}else{$('#bfA').value=lo;$('#bfB').value=hi;}});
for(const [s,a,b] of [['#chX','#chX0','#chX1'],['#chY','#chY0','#chY1']]) $(s).addEventListener('change',()=>{const [lo,hi]=S.M.pr[+$(s).value];$(a).value=lo;$(b).value=hi;});
const TABS=['series','spectrum','chart','bifurcation','lyapunov','notes'];
function showTab(t){if(!TABS.includes(t)) t='series';for(const x of TABS) $('#v-'+x).hidden=x!==t;for(const b of $$('.tabs button')) b.setAttribute('aria-selected',b.dataset.t===t);}
for(const b of $$('.tabs button')) b.addEventListener('click',()=>{if(location.hash==='#'+b.dataset.t) showTab(b.dataset.t);else location.hash=b.dataset.t;});
window.addEventListener('hashchange',()=>showTab(location.hash.slice(1)));
const redrawAll=()=>{readPal();for(const p of plots) p.draw();p3.draw();if(CH) drawChart();};
const themeObs=new MutationObserver(redrawAll);themeObs.observe(document.documentElement,{attributes:true,attributeFilter:['data-theme','class']});
try{matchMedia('(prefers-color-scheme: dark)').addEventListener('change',redrawAll);}catch(e){}

readPal();showTab(location.hash.slice(1));
let saved=null;try{saved=JSON.parse(localStorage.getItem('tdlab.v1')||'null');}catch(e){}
if(saved&&saved.preset==='custom'){
  $('#preset').value='custom';S.preset={id:'custom'};$('#pnote').innerHTML='<p>Your last custom model, restored.</p>';
  $('#eq').value=saved.eq;$('#par').value=saved.par;$('#hist').value=saved.hist;$('#h').value=saved.h;$('#T').value=saved.T;
  if(apply()) genericDefaults();else loadPreset('mg');
}else loadPreset(saved&&PRESETS.some(p=>p.id===saved.preset)?saved.preset:'mg');
}

if('serviceWorker' in navigator && /^https?:$/.test(location.protocol)){
  window.addEventListener('load',()=>navigator.serviceWorker.register('sw.js').catch(()=>{}));
}
