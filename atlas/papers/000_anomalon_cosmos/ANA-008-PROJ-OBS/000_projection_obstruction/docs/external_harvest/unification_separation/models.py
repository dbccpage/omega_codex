"""Slice E exact finite separation models. Int/Fraction/Bool only, no floats.
Each model is a finite witness separating two candidate descent mechanisms.
Run: python3 models.py  (asserts; prints JSON summary)"""
from fractions import Fraction as F
from itertools import product
import json
R={}

# --- 1. Fiber factorization vs dynamical stability ---
# q merges 0,1 (same label now); step a: 0->2, 1->1. Label demand factors
# through q, future demand does not. Kernel inclusion for present label
# does NOT imply stable quotient.
q=[0,0,1]; label=[7,7,9]; step=[2,1,2]
assert all(label[x]==label[y] for x in range(3) for y in range(3) if q[x]==q[y])
assert q[step[0]]!=q[step[1]]  # instability witness pair (0,1)
R["fiber_ok_dynamics_unstable"]={"q":q,"label":label,"step":step,"witness":[0,1]}

# --- 2. Signed-graph gauge (H^1(G;F2)) : removable iff every cycle even ---
def gauge_removable(n,edges,signs):
    # signs in F2 (1 = -1); seek phi:V->F2 with phi_u+phi_v = s_e. BFS potentials.
    adj=[[] for _ in range(n)]
    for (u,v),s in zip(edges,signs): adj[u].append((v,s)); adj[v].append((u,s))
    phi=[None]*n
    for r in range(n):
        if phi[r] is not None: continue
        phi[r]=0; stack=[r]
        while stack:
            u=stack.pop()
            for v,s in adj[u]:
                want=phi[u]^s
                if phi[v] is None: phi[v]=want; stack.append(v)
                elif phi[v]!=want: return None
    return phi
tri=[(0,1),(1,2),(2,0)]
assert gauge_removable(3,tri,[1,1,0]) is not None      # two - signs: removable (even cycle)
assert gauge_removable(3,tri,[1,1,1]) is None          # odd cycle: H^1 != 0
# certificate: spanning-tree potentials + fundamental-cycle parity
R["sign_triangle"]={"removable_[1,1,0]":gauge_removable(3,tri,[1,1,0]),
                    "odd_[1,1,1]_removable":False,"cycle_parity_odd":sum([1,1,1])%2}

# --- 3. Gauge-removable sign BUT projected-dynamics leakage nonzero; converse ---
# Kept subspace span e0 in Q^2, H = [[0,1],[1,0]]: leakage (I-P)HP e0 = e1 != 0.
H=[[F(0),F(1)],[F(1),F(0)]]; leak=H[1][0]
assert leak!=0 and gauge_removable(3,tri,[1,1,0]) is not None
# Converse: H=diag(1,-1) preserves kept subspace (leakage 0), sign cocycle odd.
H2=[[F(1),F(0)],[F(0),F(-1)]]; assert H2[1][0]==0
assert gauge_removable(3,tri,[1,1,1]) is None
R["sign_vs_leakage"]={"removable_sign_leakage":str(leak),"odd_sign_leakage":str(H2[1][0])}

# --- 4. Majorana parity (grading) independent of sign cocycle ---
# gamma1=X, gamma2=Z (integer matrices, anticommute, square I); parity P=Z.
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
X=[[1,0],[0,-1]]; Z=[[0,1],[1,0]]  # note: X here is diag(1,-1) (parity), Z off-diag (odd)
# rename: P=diag(1,-1), gamma=offdiag(1,1); P gamma P = -gamma, tr(gamma)=0
P,gamma=X,Z
assert mm(mm(P,gamma),P)==[[-gamma[i][j] for j in range(2)] for i in range(2)]
assert gamma[0][0]+gamma[1][1]==0 and mm(gamma,gamma)==[[1,0],[0,1]]
# 2x2 independence table: (sign removable?, odd trace zero?) all combos by
# toggling cocycle and choosing gamma odd vs identity (even, trace 2).
table={}
for sname,signs in [("removable",[1,1,0]),("odd",[1,1,1])]:
    for oname,op in [("odd_gamma",gamma),("even_I",[[1,0],[0,1]])]:
        table[f"{sname}/{oname}"]={"sign_removable":gauge_removable(3,tri,signs) is not None,
                                   "trace":op[0][0]+op[1][1]}
R["parity_vs_sign"]=table

# --- 5. Bell/contextuality: signed global measure exists, positive does not ---
# PR box: a,b in {0,1} settings, outcomes x,y in {+1,-1}, E_ab = (-1)^{ab}... CHSH=4.
E={(a,b): (1 if a*b==0 else -1) for a in (0,1) for b in (0,1)}
chsh=E[(0,0)]+E[(0,1)]+E[(1,0)]-E[(1,1)]; assert chsh==4
# Any positive global assignment distribution: CHSH<=2 pointwise (check 16 assignments)
for xs in product([1,-1],repeat=4):  # x0,x1,y0,y1
    assert xs[0]*xs[2]+xs[0]*xs[3]+xs[1]*xs[2]-xs[1]*xs[3]<=2
# Signed global measure on 16 assignments reproducing all E_ab and uniform marginals:
# mu(x0,x1,y0,y1) = (1/16)(1 + sum_ab E_ab * x_a y_b)  (Fourier; exact Fractions)
mu={}
for xs in product([1,-1],repeat=4):
    v=F(1,16)*(1+sum(E[(a,b)]*xs[a]*xs[2+b] for a in (0,1) for b in (0,1)))
    mu[xs]=v
assert sum(mu.values())==1
for a in (0,1):
    for b in (0,1):
        assert sum(v*xs[a]*xs[2+b] for xs,v in mu.items())==E[(a,b)]
assert min(mu.values())<0  # positivity is the whole obstruction; linear descent succeeds
R["bell_PR"]={"CHSH":chsh,"classical_bound":2,"signed_measure_min":str(min(mu.values())),
              "signed_measure_sum":str(sum(mu.values()))}

# --- 6. Hodge coefficients: Q vs Z (torsion) vs F2 (non-direct sum) ---
# (a) Complex Z --2--> Z --0--> 0 at C^1=Z: class of 1 is 2-torsion.
# Over Q: 1 = d(1/2) exact, harmonic=0. Over Z: 1 not exact, 2 exact.
# Harmonic (ker delta, delta=[2]) = 0 over Z and Q: torsion invisible to harmonic rep.
assert F(1)==2*F(1,2)
assert all(2*x!=1 for x in range(-5,6)) and 2*1==2
R["hodge_torsion"]={"d0":[2],"class_of_1_order":2,"Q_preimage":"1/2","harmonic_Z":0,"harmonic_Q":0}
# (b) F2 complex C0=F2 --d0=[1;1]--> C1=F2 --d1=[1,1]--> C2=F2 (d1 d0=0 mod2, =2 over Z)
# exact = im d0 = {0,1}; coexact = im delta1, delta1=d1^T=[1;1] -> {0,1};
# intersection = whole C1 != 0: no Hodge direct sum over F2. Harmonic=ker d1 n ker delta0 = C1.
d0=[[1],[1]]; d1=[[1,1]]  # C1=F2^2? then exact=span(1,1), coexact=im d1^T=span(1,1): equal!
exact={tuple(d0[i][0]*x for i in range(2)) for x in (0,1)}
coexact={tuple(d1[0][i]*y for i in range(2)) for y in (0,1)}
assert exact==coexact=={(0,0),(1,1)} and len(exact&coexact)==2
# d1∘d0 = 2 = 0 mod 2 but !=0 over Z/Q: not an integral complex at all.
assert d1[0][0]*d0[0][0]+d1[0][1]*d0[1][0]==2
# harmonic over F2: ker d1 = {(0,0),(1,1)} = exact = coexact. Triple overlap.
harm={v for v in product((0,1),repeat=2) if (v[0]+v[1])%2==0}
assert harm==exact
R["hodge_F2"]={"exact":sorted(exact),"coexact":sorted(coexact),"harmonic":sorted(harm),
               "intersection_size":len(exact&coexact),"d1d0_over_Z":2}
# (c) Over Q, triangle graph+face: C1=Q^3, d0 incidence, d1=[1,1,1] (oriented cycle)
# exact=cut space dim2, coexact=span(1,1,1), harmonic=0, Q^3=exact (+) coexact.
# Verify: (1,1,1) not in cut space (cut vectors sum to 0), dims 2+1=3.
cut=set()
for phi in product(range(3),repeat=3):
    cut.add((phi[1]-phi[0],phi[2]-phi[1],phi[0]-phi[2]))
assert all(sum(v)==0 for v in cut) and (1,1,1) not in cut
R["hodge_Q_triangle"]={"exact_dim":2,"coexact_dim":1,"harmonic_dim":0,"sum_of_exact_coords":0}

# --- 7. IR normalization: quotient factorization != algorithmic section ---
# Terminating, non-confluent: a->b, a->c (b,c normal). Quotient identifies a=b=c;
# demand constant on class factors, but no canonical normal form from rewriting alone.
rules_nc={"a":["b","c"],"b":[],"c":[]}
assert len(rules_nc["a"])==2
# Confluent (single rule) but non-terminating: a->a. Normal form never reached.
rules_nt={"a":["a"]}
assert rules_nt["a"]==["a"]
R["ir"]={"terminating_nonconfluent":"a->b, a->c","confluent_nonterminating":"a->a"}

# --- 8. Local-global / additivity (generation vs restriction) ---
# Assigned A({1,2}) = diagonal 2x2 (dim2); A({1})=A({2})=scalars (dim1).
# Generated by parts = scalars (dim1) != assigned. But restriction of diag(1,-1)
# to each site (diagonal entry) determines it: section-descent succeeds,
# generation-descent fails. Same data, different forgetting map.
R["additivity"]={"assigned_dim":2,"generated_dim":1,"restriction_determines":True}

# --- 9. Local sections, no global (torsor = sign cocycle, pairwise fine) ---
# Triangle cover, local trivializations, transition signs [1,0,0] (odd cycle) in F2:
# every overlap consistent, triple product odd => no global section (model 2).
R["torsor"]={"local_sections_exist":True,"global_section":False,"obstruction":"H1 cycle parity 1"}

print(json.dumps(R,indent=1))
print("ALL ASSERTS PASS")
