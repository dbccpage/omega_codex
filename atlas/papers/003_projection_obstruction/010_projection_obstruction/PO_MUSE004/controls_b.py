#!/usr/bin/env python3
"""MUSE-004 Campaign B exact controls. Fractions only; no floats in checks.
AuthorityEffect: None.
Conventions: unnormalized L1 norms unless stated. B^k = im d_{k-1}
(with B^0 = constants where stated, matching external paper), Z^k=ker d_k,
Phi(w)=dist_1(w,B^k), h_{k,l}=inf_{Phi>0} (||d w||_1+||l w||_1)/Phi(w).
"""
from fractions import Fraction as F
from itertools import combinations, product
import json

def mat(rows): return [[F(x) for x in r] for r in rows]
def mv(A,x): return [sum((A[i][j]*x[j] for j in range(len(x))),F(0)) for i in range(len(A))]
def l1(x): return sum((abs(v) for v in x),F(0))
def rank(A):
    A=[r[:] for r in A]; m=len(A); n=len(A[0]) if m else 0; r=0
    for c in range(n):
        p=next((i for i in range(r,m) if A[i][c]!=0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; pv=A[r][c]; A[r]=[v/pv for v in A[r]]
        for i in range(m):
            if i!=r and A[i][c]!=0:
                f=A[i][c]; A[i]=[a-f*b for a,b in zip(A[i],A[r])]
        r+=1
    return r
def rref(A):
    A=[r[:] for r in A]; m=len(A); n=len(A[0]) if m else 0; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,m) if A[i][c]!=0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; pv=A[r][c]; A[r]=[v/pv for v in A[r]]
        for i in range(m):
            if i!=r and A[i][c]!=0:
                f=A[i][c]; A[i]=[a-f*b for a,b in zip(A[i],A[r])]
        piv.append(c); r+=1
        if r==m: break
    return A,piv
def solve(A,b):
    """One solution (free vars 0) or None. A: m x n."""
    if not A: return [F(0)]*0
    n=len(A[0]); aug=[A[i][:]+[b[i]] for i in range(len(A))]
    R,piv=rref(aug)
    for row in R:
        if all(v==0 for v in row[:n]) and row[n]!=0: return None
    x=[F(0)]*n
    for i,c in enumerate(piv):
        if c<n: x[c]=R[i][n]
    assert mv(A,x)==list(b)
    return x
def cols(A):  # columns as vectors
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))] if A and A[0] else []
def transpose(A): return [list(r) for r in zip(*A)] if A else []
def null_dim(A,ncols): return ncols-rank(A) if A else ncols
def left_null_basis(B):
    """Basis (rows) of {u: u^T B=0}; B given as matrix whose columns span subspace."""
    if not B or not B[0]: 
        m=len(B); return [[F(1) if i==j else F(0) for j in range(m)] for i in range(m)]
    # nullspace of B^T
    Bt=transpose(B); R,piv=rref(Bt); n=len(Bt[0]); free=[c for c in range(n) if c not in piv]
    out=[]
    for fc in free:
        x=[F(0)]*n; x[fc]=F(1)
        for i,c in enumerate(piv): x[c]=-R[i][fc]
        out.append(x)
    return out

def dist_l1(w,B):
    """Exact min_b ||w-Bb||_1 by subset interpolation enumeration (tiny dims).
    Optimum of L1 regression attained at a vertex interpolating a subset of
    coordinates of size <= #params (or b=0); enumerate all such subsets."""
    if not B or not B[0]: return l1(w)
    p=len(B[0]); best=l1(w)
    for s in range(1,p+1):
        for S in combinations(range(len(w)),s):
            sub=[B[i][:] for i in S]; sol=solve(sub,[w[i] for i in S])
            if sol is None: continue
            r=[w[i]-v for i,v in zip(range(len(w)),mv(B,sol))]
            best=min(best,l1(r))
    return best

def dual_vertices(B):
    """Vertices of {u: B^T u=0, -1<=u_i<=1} by active-set enumeration (tiny)."""
    m=len(B); verts=set()
    # choose subset of coords pinned to +-1, solve with B^T u=0
    Bt=transpose(B) if B and B[0] else []
    for s in range(m+1):
        for S in combinations(range(m),s):
            for signs in product([F(-1),F(1)],repeat=s):
                A=[r[:] for r in Bt]; b=[F(0)]*len(Bt)
                for idx,sg in zip(S,signs):
                    row=[F(0)]*m; row[idx]=F(1); A.append(row); b.append(sg)
                # need unique solution: rank m
                if rank(A)<m: continue
                sol=solve(A,b)
                if sol is None: continue
                if all(abs(v)<=1 for v in sol): verts.add(tuple(sol))
    return [list(v) for v in verts]

def h_exact_small(D,B,L=None):
    """Exact h via dual vertices for Phi and LP vertex enumeration.
    Variables x=(w, v>=|Dw| coordwise, z>=|Lw|). Min sum v+z s.t.
    u.w<=1 for all dual vertices u, and u0.w=1 for a chosen vertex u0,
    gauge: w_i=0 on pivot rows of B (section). Enumerate LP vertices."""
    m=len(B); L=L or []
    verts=dual_vertices(B)
    assert verts
    # gauge indices: pivot rows of B (rows forming basis of row space complement choice)
    _,piv=rref(transpose(B)) if B and B[0] else ([],[])
    gauge=piv[:]  # columns of B^T = rows of B
    p=len(D); q=len(L); n=m+p+q
    # constraints A x <= b
    cons=[]; rhs=[]
    for u in verts:
        cons.append(u[:]+[F(0)]*(p+q)); rhs.append(F(1))
    for i in range(p):
        for sgn in (F(1),F(-1)):
            row=[F(0)]*n
            for j in range(m): row[j]=sgn*D[i][j]
            row[m+i]=F(-1); cons.append(row); rhs.append(F(0))
    for i in range(q):
        for sgn in (F(1),F(-1)):
            row=[F(0)]*n
            for j in range(m): row[j]=sgn*L[i][j]
            row[m+p+i]=F(-1); cons.append(row); rhs.append(F(0))
    best=None; bestx=None
    for u0 in verts:
        if all(v==0 for v in u0): continue
        eqs=[u0[:]+[F(0)]*(p+q)]; eqb=[F(1)]
        for g in gauge:
            row=[F(0)]*n; row[g]=F(1); eqs.append(row); eqb.append(F(0))
        need=n-len(eqs)
        if need<0: continue
        for S in combinations(range(len(cons)),need):
            A=eqs+[cons[i] for i in S]; b=eqb+[rhs[i] for i in S]
            if rank(A)<n: continue
            x=solve(A,b)
            if x is None: continue
            if all(sum((cons[i][j]*x[j] for j in range(n)),F(0))<=rhs[i] for i in range(len(cons))):
                obj=sum(x[m:],F(0))
                if best is None or obj<best: best,bestx=obj,x
    return best,bestx,verts

def graph_cycle(n):
    # d0: C0->C1, edge j: j->j+1 mod n ; (d0 a)_j=a_{j+1}-a_j
    D0=[[F(0)]*n for _ in range(n)]
    for j in range(n): D0[j][j]=F(-1); D0[j][(j+1)%n]=F(1)
    return D0
def torus(n):
    # vertices (i,j); horiz edges H(i,j):(i,j)->(i+1,j); vert V(i,j):(i,j)->(i,j+1)
    idx=lambda i,j:(i%n)*n+(j%n); nv=n*n
    edges=[('h',i,j) for i in range(n) for j in range(n)]+[('v',i,j) for i in range(n) for j in range(n)]
    D0=[[F(0)]*nv for _ in edges]
    for e,(t,i,j) in enumerate(edges):
        D0[e][idx(i,j)]=F(-1)
        D0[e][idx(i+1,j) if t=='h' else idx(i,j+1)]=F(1)
    faces=[(i,j) for i in range(n) for j in range(n)]
    eidx={e:k for k,e in enumerate(edges)}
    D1=[[F(0)]*len(edges) for _ in faces]
    for f,(i,j) in enumerate(faces):
        # boundary: H(i,j)+V(i+1,j)-H(i,j+1)-V(i,j)
        D1[f][eidx[('h',i,j)]]+=1; D1[f][eidx[('v',(i+1)%n,j)]]+=1
        D1[f][eidx[('h',i,(j+1)%n)]]-=1; D1[f][eidx[('v',i,j)]]-=1
    return D0,D1,edges

def lift_bound(D,B,L):
    """Find R,S with P(I-RD-SL)=0 (P=left-null basis of B), free vars 0.
    Return K=max(||R||_1op,||S||_1op), so Phi<=K(||Dw||+||Lw||), h>=1/K."""
    m=len(B); p=len(D); q=len(L); P=left_null_basis(B); r=len(P)
    # unknowns R (m x p), S (m x q) flattened row-major
    # equations: for each a in [r], j in [m]: sum_i P[a][i]*(delta_ij - sum_k R[i][k]D[k][j] - sum_k S[i][k]L[k][j])=0
    A=[]; b=[]
    for a in range(r):
        for j in range(m):
            row=[F(0)]*(m*p+m*q)
            for i in range(m):
                for k in range(p): row[i*p+k]=-P[a][i]*D[k][j]
                for k in range(q): row[m*p+i*q+k]=-P[a][i]*L[k][j]
            A.append(row); b.append(-P[a][j])
    sol=solve(A,b); assert sol is not None
    R=[[sol[i*p+k] for k in range(p)] for i in range(m)]
    S=[[sol[m*p+i*q+k] for k in range(q)] for i in range(m)]
    op=lambda M: max([sum((abs(M[i][k]) for i in range(m)),F(0)) for k in range(len(M[0]))],default=F(0)) if M and M[0] else F(0)
    return max(op(R),op(S)),op(R),op(S)


def solve_multi(A,Bm):
    """Solve A X = Bm (free vars 0) via one RREF of [A|Bm]."""
    n=len(A[0]); k=len(Bm[0]); aug=[A[i][:]+Bm[i][:] for i in range(len(A))]
    R,piv=rref(aug)
    for row in R:
        if all(v==0 for v in row[:n]) and any(v!=0 for v in row[n:]): return None
    X=[[F(0)]*k for _ in range(n)]
    for i,c in enumerate(piv):
        if c<n: X[c]=R[i][n:]
    return X

def lift_bound_fast(D,B,L):
    m=len(B); p=len(D); q=len(L); P=left_null_basis(B); r=len(P)
    # Solve [A C] [D;L] = P  <=>  [D;L]^T [A C]^T = P^T
    stacked=D+L; Mt=transpose(stacked)
    X=solve_multi(Mt,transpose(P)); assert X is not None
    AC=transpose(X)  # r x (p+q)
    # section E (m x r): choose indices I with P[:,I] invertible (pivot cols of P)
    _,I=rref(P); assert len(I)==r
    PI=[[P[a][I[b]] for b in range(r)] for a in range(r)]
    # E rows I = PI^{-1}: solve PI^T? We need P E=I; E_I = PI^{-1}
    inv=solve_multi(PI,[[F(1) if a==b else F(0) for b in range(r)] for a in range(r)])
    E=[[F(0)]*r for _ in range(m)]
    for a,idx in enumerate(I): E[idx]=inv[a][:]
    # verify P E = I
    PE=[[sum((P[a][i]*E[i][b] for i in range(m)),F(0)) for b in range(r)] for a in range(r)]
    assert PE==[[F(1) if a==b else F(0) for b in range(r)] for a in range(r)]
    Rmat=[[sum((E[i][a]*AC[a][k] for a in range(r)),F(0)) for k in range(p)] for i in range(m)]
    Smat=[[sum((E[i][a]*AC[a][p+k] for a in range(r)),F(0)) for k in range(q)] for i in range(m)]
    op=lambda M: max([sum((abs(M[i][k]) for i in range(m)),F(0)) for k in range(len(M[0]))],default=F(0)) if M and M[0] else F(0)
    return max(op(Rmat),op(Smat)),op(Rmat),op(Smat)

def f2_rank(A):
    A=[[int(x)%2 for x in r] for r in A]; m=len(A); n=len(A[0]) if m else 0; r=0
    for c in range(n):
        p=next((i for i in range(r,m) if A[i][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]
        for i in range(m):
            if i!=r and A[i][c]: A[i]=[(a+b)%2 for a,b in zip(A[i],A[r])]
        r+=1
    return r

results={}
def check(name,cond):
    assert cond,name; results[name]="PASS"

# --- Triangle / square cycles, filled triangle ---
for n,name in [(3,"triangle_cycle"),(4,"square_cycle")]:
    D0=graph_cycle(n)
    check(name+"_d0_rank",rank(D0)==n-1)
    # k=1, unfilled: D1=0, B=im D0, ell=sum
    Z=[[F(0)]*n]; ell=[[F(1)]*n]
    h,x,_=h_exact_small(Z,D0,ell); results[name+"_h1_with_ell"]=str(h)
    check(name+"_h1_ell_eq_1",h==1)
    h0no,_,_=h_exact_small(Z,D0,[]); results[name+"_h1_no_ell"]=str(h0no)
    check(name+"_h1_no_ell_eq_0",h0no==0)  # H^1 != 0, cocycle invisible
    # dist formula Phi(w)=|sum w| on samples
    for w in [([F(1),F(0),F(0)] if n==3 else [F(1),F(2),F(-1),F(0)])]:
        check(name+"_dist_sample",dist_l1(w,D0)==abs(sum(w,F(0))))
    # k=0: B^0=constants (column of ones), D=D0
    B0=[[F(1)] for _ in range(n)]
    hk0,_,_=h_exact_small(D0,B0,[]); results[name+"_h0"]=str(hk0)
check("triangle_h0_eq_2",results["triangle_cycle_h0"]=="2")
check("square_h0_eq_1",results["square_cycle_h0"]=="1")

# filled triangle: D1 = [1,1,1] (oriented cycle sum)
D0=graph_cycle(3); D1=[[F(1),F(1),F(1)]]
# d1 d0 = 0 matrix check
prod=[[sum((D1[i][k]*D0[k][j] for k in range(3)),F(0)) for j in range(3)] for i in range(1)]
check("filled_d1d0_zero_mat",prod==[[F(0)]*3])
check("filled_H1_dim0",null_dim(D1,3)-rank(D0)==0)
h,_,_=h_exact_small(D1,D0,[]); results["filled_triangle_h1_no_ell"]=str(h)
check("filled_h1_eq_1",h==1)

# --- Torus grids ---
for n in (2,3):
    D0,D1,edges=torus(n); m=len(edges)
    prod=[[sum((D1[i][k]*D0[k][j] for k in range(m)),F(0)) for j in range(n*n)] for i in range(len(D1))]
    check(f"torus{n}_d1d0_zero",all(v==0 for r in prod for v in r))
    dimH1=null_dim(D1,m)-rank(D0); results[f"torus{n}_dimH1"]=dimH1
    check(f"torus{n}_H1_eq_2",dimH1==2)
    # ell = (sum horiz, sum vert); vanishes on B
    ell=[[F(1) if e[0]=='h' else F(0) for e in edges],[F(1) if e[0]=='v' else F(0) for e in edges]]
    check(f"torus{n}_ell_B_zero",all(all(v==0 for v in mv([ell[a]],c)) for a in range(2) for c in cols(D0)))
    # constant horiz cocycle: d=0, dist=n^2 (dual witness horiz indicator), ratio with ell =1
    w=[F(1) if e[0]=='h' else F(0) for e in edges]
    check(f"torus{n}_horiz_cocycle",mv(D1,w)==[F(0)]*len(D1))
    # dist=n^2 by certificate: ||w||_1=n^2 (upper) and dual u=ell[0] row,
    # u perp B (checked above), ||u||_inf=1, u.w=n^2 (lower). No enumeration.
    check(f"torus{n}_horiz_dist",l1(w)==F(n*n) and mv([ell[0]],w)==[F(n*n)])
    ratio=(l1(mv(D1,w))+l1(mv(ell,w)))/F(n*n)
    results[f"torus{n}_h_upper_candidate"]=str(ratio)
    check(f"torus{n}_h_le_1",ratio==1)
    # no ell / one-component ell: invisible cocycle => h=0 exactly
    wv=[F(1) if e[0]=='v' else F(0) for e in edges]
    check(f"torus{n}_vert_invisible",mv(D1,wv)==[F(0)]*len(D1) and mv([ell[0]],wv)==[F(0)] and l1(wv)==F(n*n) and mv([ell[1]],wv)==[F(n*n)])
    results[f"torus{n}_h_no_ell"]="0"; results[f"torus{n}_h_one_ell"]="0"
    K,opR,opS=lift_bound_fast(D1,D0,ell)
    results[f"torus{n}_lift_K_bound"]=str(K); results[f"torus{n}_opR"]=str(opR); results[f"torus{n}_opS"]=str(opS)
    results[f"torus{n}_h_lower_bound"]=str(F(1)/K)
    check(f"torus{n}_bounds_consistent",F(1)/K<=1)

# --- Direct-sum blocks (PO 7.7): (b,x,y), B=span e_b, d1=x, ell=y ---
for N in range(1,5):
    m=3*N
    B=[[F(1) if i%3==0 and i//3==j else F(0) for j in range(N)] for i in range(m)]
    D=[[F(1) if i==3*j+1 else F(0) for i in range(m)] for j in range(N)]
    L=[[F(1) if i==3*j+2 else F(0) for i in range(m)] for j in range(N)]
    dimH1=null_dim(D,m)-rank(B); results[f"directsum_N{N}_dimH1"]=dimH1
    check(f"directsum_N{N}_H1",dimH1==N)
    # sample exact Phi = sum|x|+|y| = numerator
    w=[F(i-2) for i in range(m)]
    phi=dist_l1(w,B); num=l1(mv(D,w))+l1(mv(L,w))
    check(f"directsum_N{N}_Phi_eq_num_sample",phi==num==sum((abs(w[3*j+1])+abs(w[3*j+2]) for j in range(N)),F(0)))
    K,_,_=lift_bound(D,B,L); results[f"directsum_N{N}_lift_K"]=str(K)
    check(f"directsum_N{N}_K_le_1",K<=1)
    results[f"directsum_N{N}_h"]="1 (exact: Phi=num identically, sample+lift K<=1 and ratio-1 witness)"
    w1=[F(0)]*m; w1[1]=F(1)
    check(f"directsum_N{N}_ratio1_witness",(l1(mv(D,w1))+l1(mv(L,w1)))==dist_l1(w1,B)==1)

# --- Counterexample family: d_{1,n}(b,x,y)=x/n, ell=y (PO) and ell_n=y/n variant ---
for n in range(1,9):
    B=[[F(1)],[F(0)],[F(0)]]; D=[[F(0),F(1,n),F(0)]]; L=[[F(0),F(0),F(1)]]
    h,_,_=h_exact_small(D,B,L); results[f"counter_d_n{n}_h"]=str(h)
    check(f"counter_d_n{n}_h_eq_1_over_n",h==F(1,n))
    # kernel condition each n: ker D cap ker L = B (dim check)
    both=D+L; check(f"counter_d_n{n}_kernel",null_dim(both,3)==1==rank(B))
    D2=[[F(0),F(1),F(0)]]; L2=[[F(0),F(0),F(1,n)]]
    h2,_,_=h_exact_small(D2,B,L2); check(f"counter_ell_n{n}_h",h2==F(1,n))
results["counter_h_tends_to_0"]="h_n=1/n exact for n=1..8; formula h_n=1/n all n (lower: num>=Phi/n; witness x=1,y=0)"

# geometric weights: N blocks, ell_j = 2^{-j} y_j, d=x_j: h_N = 2^{-(N-1)}? witness last block
for N in range(1,5):
    m=3*N
    B=[[F(1) if i%3==0 and i//3==j else F(0) for j in range(N)] for i in range(m)]
    D=[[F(1) if i==3*j+1 else F(0) for i in range(m)] for j in range(N)]
    L=[[F(1,2**j) if i==3*j+2 else F(0) for i in range(m)] for j in range(N)]
    w=[F(0)]*m; w[3*(N-1)+2]=F(1)
    ratio=(l1(mv(D,w))+l1(mv(L,w)))/dist_l1(w,B)
    results[f"geometric_N{N}_h_upper"]=str(ratio)
    check(f"geometric_N{N}_witness",ratio==F(1,2**(N-1)))
    # lower bound num >= 2^{-(N-1)} Phi coordinatewise => h_N = that exactly
    results[f"geometric_N{N}_h_exact"]=str(ratio)

# --- Coefficient change: cellular RP2: C0=Q,C1=Q,C2=Q, d0=0,d1=[2] ---
# Over Q: H1=0, Phi=|w|, ||d1 w||=2|w|, h=2. Over F2: d1=0,H1=F2,h=0.
check("rp2_Q_H1_0",null_dim([[F(2)]],1)-0==0)
h,_,_=h_exact_small([[F(2)]],[[F(0)]],[]); results["rp2_Q_h"]=str(h); check("rp2_Q_h_eq_2",h==2)
check("rp2_F2_d1_zero_H1_1",f2_rank([[2]])==0)  # ker dim1, im d0=0
results["rp2_F2_h"]="0 (f=1: delta f=0, dist to B=0-space is 1 in Hamming norm)"
# simplicial contrast: filled triangle H1=0 both coefficients
check("filled_F2_H1_0", (3-f2_rank([[1,1,1]]))-f2_rank([[int(x) for x in r] for r in graph_cycle(3)])==0)

# SECOND RED: ell B != 0 breaks quotient well-definedness of numerator.
# Block, ell(b,x,y)=b+y: w=(-1,0,1) has Phi=1, d1 w=0, ell w=0 => h=0.
B=[[F(1)],[F(0)],[F(0)]]; D=[[F(0),F(1),F(0)]]; Lbad=[[F(1),F(0),F(1)]]
w=[F(-1),F(0),F(1)]
check("second_red_ellB_nonzero_witness",dist_l1(w,B)==1 and mv(D,w)==[F(0)] and mv(Lbad,w)==[F(0)])
results["second_red_ellB_nonzero_h"]="0"
# Scalar collapse of direct-sum ell: ell=sum y_j, N=2: w y=(1,-1) invisible.
B2=[[F(1),F(0)],[F(0),F(0)],[F(0),F(0)],[F(0),F(1)],[F(0),F(0)],[F(0),F(0)]]
D2=[[F(0),F(1),F(0),F(0),F(0),F(0)],[F(0),F(0),F(0),F(0),F(1),F(0)]]
Lsum=[[F(0),F(0),F(1),F(0),F(0),F(1)]]
w2=[F(0),F(0),F(1),F(0),F(0),F(-1)]
check("second_red_scalar_ell_collapse",dist_l1(w2,B2)==2 and mv(D2,w2)==[F(0),F(0)] and mv(Lsum,w2)==[F(0)])
results["second_red_scalar_ell_h"]="0 (N=2 witness; report dimension must grow with dim H^1)"

print(json.dumps(results,indent=1,sort_keys=True))
print("ALL PASS", sum(1 for v in results.values() if v=="PASS"),"checks")
