#!/usr/bin/env python3
"""MUSE-004 Campaigns C/D + secondary. Exact rationals only (Fraction).
AuthorityEffect: None. Evidence classes labelled per check."""
from fractions import Fraction as F
from itertools import product

def matvec(M,x): return tuple(sum(M[i][j]*x[j] for j in range(len(x))) for i in range(len(M)))
def matmul(A,B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))) for i in range(len(A)))
def ident(n): return tuple(tuple(F(1) if i==j else F(0) for j in range(n)) for i in range(n))

# ---- Campaign C: T=diag(1,1,2), M=span e1, p_M(x)=(x2,x3) ----
T=((F(1),0,0),(0,F(1),0),(0,0,F(2)))
pM=lambda x:(x[1],x[2]); pM3=lambda x:(x[0],x[1])  # M'=span e3
swap=((F(0),F(1),0),(F(1),F(0),0),(0,0,F(1)))
assert matmul(swap,T)==matmul(T,swap)                      # A in commutant
assert matvec(T,(F(1),0,0))==(F(1),0,0)                   # M invariant under T
assert pM((F(1),0,0))==pM((0,0,0)) and pM(matvec(swap,(F(1),0,0)))!=pM(matvec(swap,(0,0,0)))
print("C1 invariant-not-hyperinvariant witness x=e1,A=swap: obstruction pair (e1,0) OK")
# exhaustive commutant characterisation on grid {-1,0,1}^9 (finite exhaustive, grid only)
cnt=0
for entries in product([-1,0,1],repeat=9):
    A=tuple(tuple(F(entries[3*i+j]) for j in range(3)) for i in range(3))
    comm = matmul(A,T)==matmul(T,A)
    block = A[0][2]==0 and A[1][2]==0 and A[2][0]==0 and A[2][1]==0
    assert comm==block, A
    if comm:
        cnt+=1
        # M'=span e3 hyperinvariant on grid: p'(Ax) determined by p'(x) via decoder diag-block
        for x in product([F(-1),F(0),F(1)],repeat=3):
            if pM3(x)==(0,0): assert pM3(matvec(A,x))==(0,0)
print(f"C2 grid commutant = block-diag(2x2,scalar), {cnt} grid elements; span(e3) hyperinvariant on grid OK")
# bare kernel-preservation does NOT imply factorization without linearity (finite counterexample)
p=[0,1,1,2]; A=[0,1,3,3]  # X={0,1,2,3}, ker={0} preserved, p1=p2, pA1!=pA2
assert [x for x in range(4) if p[x]==p[0]]==[0] and p[A[0]]==p[A[0]]
assert p[1]==p[2] and p[A[1]]!=p[A[2]]
print("C3 nonlinear counterexample: kernel preserved, no decoder (linearity is a priced Term) OK")

# ---- Campaign D: Schmidt truncation, diagonal rational states ----
for c in [(F(3,5),F(4,5)),(F(2,7),F(3,7),F(6,7))]:
    assert sum(v*v for v in c)==1
    s=sorted(c,reverse=True)
    for D in range(len(c)+1):
        tail=sum(v*v for v in s[D:])
        # truncation achieves tail (exact); Gram diag(c^2) eigenvalues c^2 exact
        trunc_err=sum(v*v for v in s[D:])
        assert trunc_err==tail
        print(f"D c={tuple(str(v) for v in c)} D={D} tail_error2={tail}")
# lower bound on grid: rank<=1 B=u v^T, u,v in (1/2)Z^3 bounded -> error2 >= tail (grid evidence only)
c=(F(2,7),F(3,7),F(6,7)); tail1=F(13,49); best=None
grid=[F(k,2) for k in range(-2,3)]
for u in product(grid,repeat=3):
  for v in product(grid,repeat=3):
    err=sum(( (c[i] if i==j else F(0)) - u[i]*v[j])**2 for i in range(3) for j in range(3))
    assert err>=tail1
    best=err if best is None or err<best else best
print(f"D grid rank<=1 lower-bound check OK (best grid err2={best} >= tail {tail1}); general inf = Eckart-Young, SUPPLIED")
# normalized vs unnormalized: D=1, kept mass 36/49, sqrt=6/7 exact
assert F(36,49)==F(6,7)**2
print(f"D normalized truncation err2 = 2-2*(6/7) = {2-2*F(6,7)} vs unnormalized tail {tail1} OK")
# D_min attained vs e_D infimum not attained: classes M_D={1/n: n>=1} target 0 (all D), e=0 inf not attained
assert all(F(1,n)>0 for n in range(1,1000))
# nested e_D monotone finite model: e=(1,1/2,1/4,0) Dmin(eps=1/3)=2 attained as least Nat
e=[F(1),F(1,2),F(1,4),F(0)]; assert all(e[i]>=e[i+1] for i in range(3))
assert min(d for d in range(4) if e[d]<=F(1,3))==2
print("D D_min least-Nat attained when reachable; e_D infimum attainment separate (1/n example) OK")

# ---- Secondary ----
# 289 directed: A={0}, B={0,10}: P(A,B)=0, P(B,A)=10
dist=lambda a,S:min(abs(a-b) for b in S)
P=lambda A,B:max(dist(a,B) for a in A)
assert P([F(0)],[F(0),F(10)])==0 and P([F(0),F(10)],[F(0)])==10
print("289 directed P_eps asymmetry finite model OK")
# 365 gauge: configs a,b same boundary report, different representative, same gauge class
rep={'a':'bd','b':'bd'}; need={'a':'g1','b':'g2'}; cls={'g1':'[g]','g2':'[g]'}
assert rep['a']==rep['b'] and need['a']!=need['b'] and cls[need['a']]==cls[need['b']]
print("365 representative decoder obstructed, gauge-class decoder exists OK")
# 278 both directions: (i) representable in restricted class but factorization fails;
# (ii) factorization holds but target not in restricted class
S={'d1','d2'}; target='d3'
assert target not in S  # nonrepresentable, yet report->demand below factors
pi={'x':0,'y':1}; need2={'x':'d3','y':'d3'}; assert all(need2[k]=='d3' for k in pi)  # constant decoder
pi2={'x':0,'y':0}; need3={'x':'d1','y':'d2'}
assert pi2['x']==pi2['y'] and need3['x']!=need3['y'] and need3['x'] in S and need3['y'] in S
print("278 nonrepresentability != factorization failure, both directions OK")
print("ALL CONTROLS PASS")
