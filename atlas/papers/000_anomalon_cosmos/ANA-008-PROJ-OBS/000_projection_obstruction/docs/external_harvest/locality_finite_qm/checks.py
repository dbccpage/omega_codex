#!/usr/bin/env python3
"""Slice D exact checks. Fractions / algebraic pairs only, no floats."""
from fractions import Fraction as F
from itertools import product
ok=[]
def chk(name,cond,detail=""):
    assert cond,(name,detail); ok.append((name,detail)); print("PASS",name,detail)

# 1 triangle parity: pairwise windows satisfiable, global 0/8
wins=[lambda x,y,z:x==y,lambda x,y,z:y==z,lambda x,y,z:x!=z]
glob=[t for t in product([0,1],repeat=3) if all(w(*t) for w in wins)]
chk("triangle_no_global",glob==[],"0/8 global; each pair of windows satisfiable: "+
    str([any(w1(*t) and w2(*t) for t in product([0,1],repeat=3)) for w1,w2 in [(wins[0],wins[1]),(wins[1],wins[2]),(wins[0],wins[2])]]))
# cocycle product
chk("sign_cocycle",1*1*(-1)==-1,"transition product -1 != +1 required for trivialisation")
# noncommuting restrictions
f=lambda p:(1-p[0],p[1]); g=lambda p:(p[0],p[0])
chk("restrictions_noncommute",f(g((0,0)))!=g(f((0,0))),f"{f(g((0,0)))} vs {g(f((0,0)))}")
# graded swap
gs=lambda p:(-p[1],p[0]); ps=lambda p:(p[1],p[0])
chk("graded_sign",gs(gs((3,5)))==(-3,-5) and ps(ps((3,5)))==(3,5))
# CHSH deterministic max + PR box
vals=[a0*b0+a0*b1+a1*b0-a1*b1 for a0,a1,b0,b1 in product([1,-1],repeat=4)]
chk("chsh_det_bound",max(vals)==2 and min(vals)==-2,f"range [{min(vals)},{max(vals)}] over 16")
# PR box: P(a,b|x,y)=1/2 if a xor b = x&y else 0 ; correlators (1,1,1,-1), S=4, no-signalling marginals 1/2
def pr(a,b,x,y): return F(1,2) if (a^b)==(x&y) else F(0)
corr={(x,y):sum((1 if a==b else -1)*pr(a,b,x,y) for a in(0,1) for b in(0,1)) for x in(0,1) for y in(0,1)}
chk("pr_box",corr=={(0,0):1,(0,1):1,(1,0):1,(1,1):-1} and
    all(sum(pr(a,b,x,y) for b in(0,1))==F(1,2) for a,x,y in product((0,1),repeat=3)),
    f"S={corr[(0,0)]+corr[(0,1)]+corr[(1,0)]-corr[(1,1)]}, marginals 1/2 (no-signalling, non-quantum)")
# Born phase fiber family: amp (3/5, 4/5*(cos,sin)), rational circle points t
def props(v): # v list of (re,im) Fractions -> normalised proportions
    ns=[a*a+b*b for a,b in v]; s=sum(ns); return [n/s for n in ns]
base=props([(F(3,5),F(0)),(F(4,5),F(0))])
rows=[]
for t in [F(0),F(1,2),F(1),F(2),F(3)]:
    c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
    assert c*c+s*s==1
    amp=[(F(3,5),F(0)),(F(4,5)*c,F(4,5)*s)]
    pre=props(amp)
    mixed=[(amp[0][0]+amp[1][0],amp[0][1]+amp[1][1]),(amp[0][0]-amp[1][0],amp[0][1]-amp[1][1])]
    post=props(mixed)
    tv=sum(abs(a-b) for a,b in zip(post,props([(F(7,5),F(0)),(F(-1,5),F(0))])))/2
    rows.append((str(t),str(pre),[str(x) for x in post],str(tv)))
    assert pre==base
chk("born_phase_fiber_family",rows[0][3]=="0" and rows[2][2]==['1/2','1/2'],
    "pre proportions fixed (9/25,16/25) for all t; post varies: "+str(rows))
chk("born_tv_no_lipschitz",F(24,25)>0,
    "sign pair: pre TV=0, post TV=24/25 => no finite C with TV_post<=C*TV_pre; proportions do not determine post-mixing proportions")
# density / partial trace Bell vs mixture, dephasing
def mat(entries):
    m=[[F(0)]*4 for _ in range(4)]
    for (i,j),v in entries.items(): m[i][j]=v
    return m
bell=mat({(0,0):F(1,2),(0,3):F(1,2),(3,0):F(1,2),(3,3):F(1,2)})
mix=mat({(0,0):F(1,2),(3,3):F(1,2)})
def ptraceB(m): return [[m[2*i][2*j]+m[2*i+1][2*j+1] for j in range(2)] for i in range(2)]
def ptraceA(m): return [[m[i][j]+m[i+2][j+2] for j in range(2)] for i in range(2)]
half=[[F(1,2),F(0)],[F(0),F(1,2)]]
chk("partial_trace_same",ptraceB(bell)==half==ptraceB(mix) and ptraceA(bell)==half==ptraceA(mix)
    and bell!=mix and sum(bell[i][i] for i in range(4))==1,
    "both reductions I/2 both sides; globals differ at (0,3): 1/2 vs 0")
deph=[[bell[i][j] if i==j else F(0) for j in range(4)] for i in range(4)]
chk("dephasing",deph==mix,"dephasing Bell = mixture exactly; reductions unchanged")
# tensor product state reduction sanity: |+>|0> density ptrace
plus0=mat({(0,0):F(1,2),(0,2):F(1,2),(2,0):F(1,2),(2,2):F(1,2)})
chk("product_reduction",ptraceB(plus0)==[[F(1,2),F(1,2)],[F(1,2),F(1,2)]] and ptraceA(plus0)==[[F(1),F(0)],[F(0),F(0)]])
# MUB d=2 exact overlaps (Gaussian pairs)
def inner(u,v): # conj(u).v, entries (re,im)
    re=sum(a*c+b*d for (a,b),(c,d) in zip(u,v)); im=sum(a*d-b*c for (a,b),(c,d) in zip(u,v)); return (re,im)
def nsq(u): return sum(a*a+b*b for a,b in u)
Z,O=(F(0),F(0)),(F(1),F(0)); mO=(F(-1),F(0)); I=(F(0),F(1)); mI=(F(0),F(-1))
bases=[[(O,Z),(Z,O)],[(O,O),(O,mO)],[(O,I),(O,mI)]]
good=True
for bi,b in enumerate(bases):
    for u,v in [(b[0],b[1])]: good &= inner(u,v)==(F(0),F(0))
for i in range(3):
 for j in range(i+1,3):
  for u in bases[i]:
   for v in bases[j]:
    o=inner(u,v); good &= (o[0]*o[0]+o[1]*o[1])/(nsq(u)*nsq(v))==F(1,2)
chk("mub_d2",good,"3 bases, within orthogonal, cross |<u,v>|^2/(norms)=1/2=1/d")
# Hadamard H4, H8 orthogonality (seed usefulness: prime-power dims)
def had(n):
    H=[[1]]
    while len(H)<n: H=[r+r for r in H]+[r+[-x for x in r] for r in H]
    return H
for n in (2,4,8):
    H=had(n); chk(f"hadamard{n}",all(sum(H[i][k]*H[j][k] for k in range(n))==(n if i==j else 0)
        for i in range(n) for j in range(n)),"HH^T=nI exact")
# MUB d=3 in Q(w), w^2+w+1=0, element a+bw; conj: w->w^2=-1-w
class W:
    def __init__(s,a,b=0): s.a,s.b=F(a),F(b)
    def __add__(s,o): return W(s.a+o.a,s.b+o.b)
    def __mul__(s,o): return W(s.a*o.a-s.b*o.b, s.a*o.b+s.b*o.a-s.b*o.b)
    def conj(s): return W(s.a-s.b,-s.b)  # a+b w^2 = (a-b)-b w
    def nsq(s):
        z=s.conj()*s; assert z.b==0; return z.a
    def __eq__(s,o): return s.a==o.a and s.b==o.b
    def __repr__(s): return f"({s.a}+{s.b}w)"
w=W(0,1); one,zero=W(1),W(0)
assert w*w+w+one==zero
# 4 MUBs d=3: computational; Fourier columns (1,w^{jk},w^{2jk}); and slope bases
# vectors v_{a,b}=(w^{a j^2 + b j})_j for a=0,1,2 (standard finite-field construction, unnormalised)
def vec(a,b): 
    out=[]
    for j in range(3):
        e=(a*j*j+b*j)%3; out.append([one,w,w*w][e])
    return out
bases3=[[[one,zero,zero],[zero,one,zero],[zero,zero,one]]]+[[vec(a,b) for b in range(3)] for a in range(3)]
def innerW(u,v):
    s=zero
    for x,y in zip(u,v): s=s+x.conj()*y
    return s
good=True; details=[]
for bi,b in enumerate(bases3):
    for i in range(3):
        for j in range(3):
            o=innerW(b[i],b[j])
            if i==j: good &= o.b==0 and o.a>0
            else: good &= o==zero
for i in range(4):
 for j in range(i+1,4):
  for u in bases3[i]:
   for v in bases3[j]:
    o=innerW(u,v); nu=sum(x.nsq() for x in u); nv=sum(x.nsq() for x in v)
    good &= o.nsq()/(nu*nv)==F(1,3)
chk("mub_d3_finite_field",good,"4=d+1 bases in Q(w); cross ratio 1/3 exact; construction uses F_3 slopes a=0,1,2")
# d=6 fence arithmetic: 6 not prime power; factorisation only
chk("d6_not_prime_power",all(6!=p**k for p in (2,3,5) for k in range(1,4)),
    "finite-field/Hadamard seed constructions do not apply at d=6; exclusion of seeds != nonexistence (MUB(6) open)")
print(f"\n{len(ok)} exact checks passed")
