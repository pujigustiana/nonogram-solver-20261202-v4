import f from"node:fs";
function R(t){let l=t.split("\n"),[W,H]=l[0].split(" ").map(Number),c=s=>s==0?[]:s.split(" ").map(Number);return{W,H,rows:l.slice(1,H+1).map(c),cols:l.slice(H+1,H+W+1).map(c)}}
let F=Float64Array,I=Int32Array,J=Int8Array,U=Uint8Array,P=new F(256),Z=new I(256),X=new F(256),Y=new I(256),A=new F(8192),G=new F(8192),D=new F(256),Q=new F(256),N=new J(128);
function M(ln,cl,q,out){
let L=ln.length,k=cl.length,W1=L+1,W2=L+2;
A.fill(0,0,(k+1)*W1);G.fill(0,0,(k+1)*W2);D.fill(0,0,W1);
P[0]=X[0]=1;Z[0]=Y[0]=0;
for(let i=0;i<L;i++){let a=q[i],b=1-a;P[i+1]=P[i]*(a||1);Z[i+1]=Z[i]+!a;X[i+1]=X[i]*(b||1);Y[i+1]=Y[i]+!b}
let pQ=(a,b)=>Z[b]>Z[a]?0:P[b]/P[a];
for(let i=0;i<=L;i++)A[i]=Y[i]?0:X[i];
for(let j=1;j<=k;j++){let len=cl[j-1];for(let i=1;i<=L;i++){let v=A[j*W1+i-1]*(1-q[i-1]);let s=i-len;if(s>=0){let bl=pQ(s,i);if(bl>0){if(j===1)v+=A[s]*bl;else if(s>=1)v+=A[(j-1)*W1+s-1]*(1-q[s-1])*bl}}A[j*W1+i]=v}}
let Zt=A[k*W1+L];if(Zt===0)return 0;
for(let i=0;i<=L;i++)G[k*W2+i]=Y[L]>Y[i]?0:X[L]/X[i];
for(let j=k-1;j>=0;j--){let len=cl[j];for(let i=L-1;i>=0;i--){let v=G[j*W2+i+1]*(1-q[i]);let e=i+len;if(e<=L){let bl=pQ(i,e);if(bl>0){let t=0;if(j===k-1)t=bl*G[k*W2+e];else if(e<L)t=bl*(1-q[e])*G[(j+1)*W2+e+1];if(t){v+=t;let bf=j===0?A[i]:i>=1?A[j*W1+i-1]*(1-q[i-1]):0;D[i]+=bf*t;D[e]-=bf*t}}}G[j*W2+i]=v}}
let run=0;for(let c=0;c<L;c++){run+=D[c];out[c]=run/Zt}return Zt}
function T(P,g,st,seed=-1){
let{W,H,rows,cols}=P,rd=new U(H),cd=new U(W);
if(seed<0){rd.fill(1);cd.fill(1)}else{rd[(seed/W)|0]=1;cd[seed%W]=1}
let rb=new J(W),ro=new J(W),cb=new J(H),co=new J(H);
let more=true;
let p=(n1,n2,ln,out,cl,df,of,s)=>{for(let o=0;o<n1;o++){if(!df[o])continue;df[o]=0;let u=0;for(let i=0;i<n2;i++){let r=s?i:o,c=s?o:i;ln[i]=g[r*W+c];if(ln[i]===0)u++}if(u>0){st.work++;if(st.work>st.budget)return 1}for(let i=0;i<n2;i++)Q[i]=ln[i]?ln[i]===1?1:0:.5;if(!M(ln,cl[o],Q,D))return 2;for(let c=0;c<n2;c++){let m=D[c],v=ln[c];if(v===1&&m<=0||v===2&&m>=1)return 2;out[c]=v||(m<=0?2:m>=1?1:0)}if(u===0)continue;for(let i=0;i<n2;i++){let r=s?i:o,c=s?o:i;if(out[i]!==ln[i]){g[r*W+c]=out[i];of[i]=1;more=true}}}return 0};
while(more){more=false;let r=p(H,W,rb,ro,rows,rd,cd,0);if(r)return r;r=p(W,H,cb,co,cols,cd,rd,1);if(r)return r}
for(let i=0;i<g.length;i++)if(g[i]===0)return 1;return 0}
let C=(v,lo,hi)=>v<lo?lo:v>hi?hi:v;
function B(P,g,st,initR,initC){
let{W,H,rows,cols}=P,n=W*H,rM=initR?initR.slice():new F(n).fill(.5),cM=initC?initC.slice():new F(n).fill(.5);
let h=(A,B,n1,n2,s)=>{for(let o=0;o<n1;o++){for(let i=0;i<n2;i++){let r=s?i:o,c=s?o:i,y=r*W+c;N[i]=g[y];Q[i]=N[i]===1?1:N[i]===2?0:C(A[y],1e-3,1-1e-3)}if(M(N.subarray(0,n2),s?cols[o]:rows[o],Q,D)===0)return -1;st.work+=5;for(let i=0;i<n2;i++){let r=s?i:o,c=s?o:i,y=r*W+c;if(g[y]!==0)continue;let a=Q[i],nv=C(D[i]*(1-a)/(D[i]*(1-a)+(1-D[i])*a),1e-6,1-1e-6);B[y]=.5*B[y]+.5*nv}}return 0};
for(let it=0;it<10;it++){if(h(cM,rM,H,W,0)<0||h(rM,cM,W,H,1)<0)return null}
return[rM,cM]}
let b=(a,c,e)=>e?e===1?1:0:a*c/(a*c+(1-a)*(1-c));
function V(P,g,st,depth,order,oi,changed,rM,cM){
let o=()=>st.work>st.budget&&(st.out=true);if(o())return false;
let s=T(P,g,st,changed);if(o())return false;
if(s===2)return false;if(s===0)return true;
let cell,v;
for(;;){if(!order||depth%32===0){let m=B(P,g,st,rM,cM);if(!m)return false;rM=m[0];cM=m[1];if(o())return false;
order=[];for(let i=0;i<g.length;i++)if(g[i]===0)order.push(i);let d=i=>Math.abs(b(rM[i],cM[i],g[i])-.5);order.sort((a,c)=>d(c)-d(a));oi=0}
let at=-1;for(let i=oi;i<order.length;i++){if(g[order[i]]===0){at=i;break}}
if(at<0){order=null;continue}
cell=order[at];v=b(rM[cell],cM[cell],g[cell])>=.5?1:2;oi=at+1;break}
for(let w of[v,3-v]){let t=g.slice();t[cell]=w;if(V(P,t,st,depth+1,order,oi,cell,rM,cM)){g.set(t);return true}if(st.out)return false}
return false}
function O(P){
let{W}=P,g=new J(W*P.H),st={work:0,budget:6e5,out:false};
V(P,g,st,0,null,0,-1);
let o="";for(let i=0;i<g.length;i++){o+=g[i]===1?"#":".";if((i+1)%W===0)o+="\n"}return o}
let{MAKEFUN_INPUT_DIR:i="/input",MAKEFUN_OUTPUT_DIR:o="/output"}=process.env;
f.mkdirSync(o,{recursive:true});
for(let id of f.readdirSync(i).sort()){let d=o+"/"+id;f.mkdirSync(d,{recursive:true});f.writeFileSync(d+"/solution.txt",O(R(f.readFileSync(i+"/"+id+"/puzzle.txt","utf8"))))}
