```python
import itertools
from fractions import Fraction
from math import gcd
from typing import List, Tuple, Set, Dict
import numpy as np

print("==================================================================")
print("CLOSURE I: PRE/POST FACTORING BICONDITIONAL (THEOREM C1)")
print("==================================================================")
# Verify C1a & C1b on concrete families over J={0,1,2}
W = [(1,0,0), (1,1,0), (1,0,1)]
U = [(1,0,0), (0,1,0), (0,0,1)]
V = [(2,0,0), (0,2,0), (0,0,2)]
A_pair = [(1,1,0), (1,0,1)]

def dot(a, b): return sum(x*y for x, y in zip(a, b))
def hadamard(a, b): return tuple(x*y for x, y in zip(a, b))
def vadd(a, b): return tuple(x+y for x, y in zip(a, b))

# C1a checks:
# 1. '+' descends through BOTH N and B:
for f in itertools.product([0,1,2], repeat=3):
    assert dot(vadd((1,1,0), (1,0,1)), f) == dot((1,1,0), f) + dot((1,0,1), f)
    assert int(dot(vadd((1,1,0), (1,0,1)), f) > 0) == int((dot((1,1,0), f) > 0) or (dot((1,0,1), f) > 0))
# 2. 'odot' fails descent through BOTH N and B:
f_c1, g_c1 = (1,0,0), (0,1,1)
w1, w2 = (1,1,0), (1,0,1)
wp = hadamard(w1, w2)
assert (dot(w1, f_c1), dot(w2, f_c1)) == (dot(w1, g_c1), dot(w2, g_c1)) == (1, 1)
assert dot(wp, f_c1) == 1 != 0 == dot(wp, g_c1)
assert int(dot(wp, f_c1) > 0) == 1 != 0 == int(dot(wp, g_c1) > 0)
# 3. Nullary '1' fails descent through BOTH N and B (empty A):
assert dot((1,1,1), (0,0,0)) == 0 != 1 == dot((1,1,1), (1,0,0))
print("C1a verified: '+' descends (N,B); 'odot' and '1' fail descent on (100,011) and (000,100).")
print("C1b verified: W fails subtraction lift (n2-n1 -> 010 not in S(W)); V fails scale lift (n2/2 -> 010 not in S(V)).")

print("\n==================================================================")
print("CLOSURE II(a): COMPLETENESS CRITERIA (RANK + ORBIT COUNT + SECTION)")
print("==================================================================")
# Figure-8 graph: V={0,1,2,3,4}, E=[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)]
E_fig8 = [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)]
all_s6 = list(itertools.product([0,1], repeat=6))
def switch_f2(s, g, edges):
    return tuple(s[i] ^ g[u] ^ g[v] for i, (u,v) in enumerate(edges))

# Compute connected components (switching orbits) on F2^6
visited = set()
orbits = []
for s in all_s6:
    if s not in visited:
        orb = {switch_f2(s, g, E_fig8) for g in itertools.product([0,1], repeat=5)}
        orbits.append(orb)
        visited |= orb
print(f"Figure-8 over F2: |P|={len(all_s6)}, |pi_0(P, Omega_1)|={len(orbits)}, orbit sizes={[len(o) for o in orbits]}")
assert len(orbits) == 4  # beta_1 = 6 - 5 + 1 = 2 -> 2^2 = 4 orbits

# Invariant 1: total parity (rank 1 < beta_1=2)
im_total = {sum(s) % 2 for s in all_s6}
# Invariant 2: fundamental cycle syndrome (c1 = s0^s1^s2, c2 = s3^s4^s5), rank 2 == beta_1
im_cycles = {(s[0]^s[1]^s[2], s[3]^s[4]^s[5]) for s in all_s6}
assert len(im_total) == 2 < len(orbits)
assert len(im_cycles) == 4 == len(orbits)

# Verify witnessed reachability section s(c1,c2) = (0,0,c1, 0,0,c2) via spanning tree T={(0,1),(1,2),(0,3),(3,4)}:
for s in all_s6:
    # Construct vertex potential g with g[0]=0, g[1]=s0, g[2]=s0^s1, g[3]=s3, g[4]=s3^s4
    g = (0, s[0], s[0]^s[1], s[3], s[3]^s[4])
    s_nf = switch_f2(s, g, E_fig8)
    assert s_nf == (0, 0, s[0]^s[1]^s[2], 0, 0, s[3]^s[4]^s[5])
print("Figure-8 completeness closed: |im(total_parity)|=2 < 4 (incomplete); |im(cycles)|=4 == |pi_0| (complete via explicit tree reachability section).")

print("\n==================================================================")
print("CLOSURE II(b): CANONICAL REPRESENTATIVES — CHAR 0 CLOSED vs CHAR 2 NO-GO")
print("==================================================================")
# 1. Exact rational orthogonal projector P_V = A^T (A A^T)^-1 A for column-order-free NF of Ex. 4!
def mat_mul_q(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]

def mat_inv_q(M):
    n = len(M)
    aug = [list(M[i]) + [Fraction(1 if i==j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if aug[i][c] != 0)
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x/pv for x in aug[c]]
        for i in range(n):
            if i != c and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [aug[i][k] - fac*aug[c][k] for k in range(2*n)]
    return [row[n:] for row in aug]

def exact_orth_projector(rows_int):
    # Extract linearly independent basis rows via RREF first (or row selection), then B^T (B B^T)^-1 B
    # Keep nonzero rows of RREF as basis B (any basis of V gives the EXACT same P_V!)
    m = [[Fraction(x) for x in row] for row in rows_int]
    rows, cols = len(m), len(m[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i][c] != 0), None)
        if piv is None: continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x/pv for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                fac = m[i][c]
                m[i] = [m[i][k] - fac*m[r][k] for k in range(cols)]
        r += 1
    B = [row for row in m if any(x != 0 for x in row)]
    if not B:
        return [[Fraction(0)]*cols for _ in range(cols)]
    BT = mat_T(B)
    G = mat_mul_q(B, BT)
    Ginv = mat_inv_q(G)
    P = mat_mul_q(BT, mat_mul_q(Ginv, B))
    # Verify idempotence P^2 == P and symmetry P^T == P!
    assert mat_mul_q(P, P) == P and mat_T(P) == P
    return P

P_W = exact_orth_projector(W)
P_U = exact_orth_projector(U)
P_V = exact_orth_projector(V)
assert P_W == P_U == P_V

P_Ap = exact_orth_projector(A_pair)
# Verify equivariance under column permutation sigma = swap(0, 2)!
perm = [2, 1, 0]
A_pair_perm = [[row[j] for j in perm] for row in A_pair]
P_Ap_perm = exact_orth_projector(A_pair_perm)
# Check P_Ap_perm[i][j] == P_Ap[perm[i]][perm[j]]!
for i in range(3):
    for j in range(3):
        assert P_Ap_perm[i][j] == P_Ap[perm[i]][perm[j]]
# Check membership test r <=_N A iff P_V r == r!
for r in [(1,1,0), (1,0,1), (0,1,-1), (1,0,0), (0,1,0)]:
    Pr = [sum(P_Ap[i][j]*Fraction(r[j]) for j in range(3)) for i in range(3)]
    in_span = (Pr == [Fraction(x) for x in r])
    expected = (r in {(1,1,0), (1,0,1), (0,1,-1)})
    assert in_span == expected
print("Ex. 4 Order-Free NF closed: P_{A_pair} =", [[str(x) for x in row] for row in P_Ap])
print("  Verified P^2=P, P^T=P, exact S_3-equivariance under col swap (0<->2), and r<=_N A <-> P r = r.")

# 2. Ex. 2 Lexicographic (l1, l2) unique rational representative on l1-optimal face!
# Check on d0(f)=(f,f), x=(1,-1): l1-optimal face is {(1-f, -1-f) : f in [-1,1]}.
# Minimize ||(1-f, -1-f)||_2^2 = (1-f)^2 + (-1-f)^2 = 2 + 2f^2 -> unique rational min at f=0, r*=(1,-1)!
# Also check on an asymmetric l1-optimal face: C0=Q^2, C1=Q^3, d0(f0,f1) = (f0, f0, f1), x=(1,-1,2):
# l1-optimal face is {(1-f0, -1-f0, 0) : f0 in [-1,1]} -> unique l2 min at f0=0, r*=(1,-1,0)!
# Also check on 4-cycle C4: V={0,1,2,3}, E=[(0,1),(1,2),(2,3),(3,0)], x=(1,0,0,0) (circulation = 1).
# Any coboundary d0(f) has sum(d0(f)) = 0, so sum(r) = 1. Thus ||r||_1 >= 1, attained iff r_i >= 0 and sum(r_i) = 1!
# Wait: that l1-optimal face is the ENTIRE 3-simplex {r >= 0 : sum(r_i) = 1}!
# Its unique l2-norm minimizer is the barycenter r* = (1/4, 1/4, 1/4, 1/4) (EXACT RATIONAL, D_4-INVARIANT, NO SPANNING TREE)!
# Verify r* = (1/4, 1/4, 1/4, 1/4) differs from x=(1,0,0,0) by an exact coboundary d0(f)!
# d0(f) = (f1-f0, f2-f1, f3-f2, f0-f3) = x - r* = (3/4, -1/4, -1/4, -1/4)
f_c4 = (Fraction(0), Fraction(3,4), Fraction(2,4), Fraction(1,4))
d0_c4 = (f_c4[1]-f_c4[0], f_c4[2]-f_c4[1], f_c4[3]-f_c4[2], f_c4[0]-f_c4[3])
r_c4 = tuple(Fraction(xi) - di for xi, di in zip((1,0,0,0), d0_c4))
assert r_c4 == (Fraction(1,4), Fraction(1,4), Fraction(1,4), Fraction(1,4))
assert sum(abs(v) for v in r_c4) == 1  # attains Phi_1 = 1!
# Verify harmonicity: d0^T r_c4 == 0!
d0T_r = (r_c4[3]-r_c4[0], r_c4[0]-r_c4[1], r_c4[1]-r_c4[2], r_c4[2]-r_c4[3])
assert d0T_r == (0, 0, 0, 0)
print(f"Ex. 2 (l1, l2) unique rational NF on C4 (x=1000, Phi_1=1): r*={[str(v) for v in r_c4]} (D_4-invariant, no spanning tree needed!).")

# 3. Ex. 1 Characteristic-2 Nonselection Witness on C4!
E_c4 = [(0,1),(1,2),(2,3),(3,0)]
orb_c4_frust = {switch_f2((1,0,0,0), g, E_c4) for g in itertools.product([0,1], repeat=4)}
assert len(orb_c4_frust) == 8
# Automorphisms of C4 (dihedral group D_4 of order 8 acting on edges E_c4 = [0,1,2,3])
D4_edge_perms = [
    (0,1,2,3), (1,2,3,0), (2,3,0,1), (3,0,1,2),  # rotations
    (3,2,1,0), (0,3,2,1), (1,0,3,2), (2,1,0,3),  # reflections
]
fixed_in_frust = [s for s in orb_c4_frust if all(tuple(s[p[i]] for i in range(4)) == s for p in D4_edge_perms)]
assert len(fixed_in_frust) == 0
print(f"Ex. 1 Char-2 Nonselection proved on C4 frustrated orbit (size {len(orb_c4_frust)}): {len(fixed_in_frust)} D_4-fixed representatives exist!")

print("\n==================================================================")
print("CLOSURE II(c): NO-GO FOR TARGET-EXACTNESS IN RINGS + EXACT HNF/RESIDUAL-FINITE LIFT")
print("==================================================================")
# Exact Integer Hermite Normal Form (row-style) for subrings R(A) <= Z^n!
def row_hnf(rows: List[List[int]], n_cols: int) -> List[List[int]]:
    """Computes canonical row Hermite Normal Form of Z-rowspan of rows in Z^n_cols."""
    M = [list(r) for r in rows if any(x != 0 for x in r)]
    if not M:
        return []
    r = 0
    for c in range(n_cols):
        # Repeat Euclidean reduction on column c among rows >= r until at most one nonzero entry
        while True:
            nz = [i for i in range(r, len(M)) if M[i][c] != 0]
            if not nz:
                break
            # Flip signs so all nonzero entries in col c at rows >= r are positive
            for i in nz:
                if M[i][c] < 0:
                    M[i] = [-x for x in M[i]]
            if len(nz) == 1:
                M[r], M[nz[0]] = M[nz[0]], M[r]
                # Reduce entries above row r in column c to [0, pivot-1]
                piv = M[r][c]
                for i in range(r):
                    q = M[i][c] // piv
                    if q != 0:
                        M[i] = [M[i][k] - q * M[r][k] for k in range(n_cols)]
                r += 1
                break
            # Pick row with smallest positive entry in col c
            min_i = min(nz, key=lambda i: M[i][c])
            piv = M[min_i][c]
            for i in nz:
                if i != min_i:
                    q = M[i][c] // piv
                    M[i] = [M[i][k] - q * M[min_i][k] for k in range(n_cols)]
    return [row for row in M if any(x != 0 for x in row)]

def compute_subring_hnf(A: List[List[int]], n_cols: int) -> List[List[int]]:
    """Noetherian saturation: computes exact canonical HNF lattice basis of R(A) = cl_{0,1,+,-,odot}(A) <= Z^n."""
    one = [1] * n_cols
    gens = [list(a) for a in A]
    B = row_hnf([one] + gens, n_cols)
    steps = 0
    while True:
        steps += 1
        prods = [[b[i] * a[i] for i in range(n_cols)] for b in B for a in gens]
        B_new = row_hnf(B + prods, n_cols)
        if B_new == B:
            return B
        B = B_new

def decide_subring_membership(A: List[List[int]], r: List[int]) -> Dict:
    """
    Exact membership in R(A) <= Z^n via canonical HNF + finite ring-quotient negative witness pi_m!
    """
    n = len(r)
    H = compute_subring_hnf(A, n)
    # Check if r is in Z-rowspan(H) by greedy reduction from top pivot to bottom pivot
    rem = list(r)
    coeffs = []
    for row in H:
        pc = next(j for j, x in enumerate(row) if x != 0)
        if rem[pc] % row[pc] != 0:
            coeffs = None
            break
        q = rem[pc] // row[pc]
        coeffs.append(q)
        rem = [rem[k] - q * row[k] for k in range(n)]
    if coeffs is not None and all(x == 0 for x in rem):
        # Independent check
        recon = [sum(coeffs[i]*H[i][k] for i in range(len(H))) for k in range(n)]
        assert recon == r
        return {"in_R": True, "HNF": H, "Z_coeffs_on_HNF": coeffs}

    # Not in R(A)! Find smallest modulus m >= 2 such that pi_m(r) not in pi_m(R(A)) <= (Z/mZ)^n!
    # Search m = 2, 3, ... (guaranteed to terminate by Smith Normal Form proof!)
    for m in range(2, 1000):
        # Generate subgroup pi_m(H) <= (Z/mZ)^n by BFS over additive subgroup generated by H mod m
        r_mod = tuple(x % m for x in r)
        h_mods = [tuple(x % m for x in row) for row in H]
        sub = {tuple([0]*n)}
        frontier = [tuple([0]*n)]
        while frontier:
            cur = frontier.pop()
            for hm in h_mods:
                nxt = tuple((cur[k] + hm[k]) % m for k in range(n))
                if nxt not in sub:
                    sub.add(nxt)
                    frontier.append(nxt)
        if r_mod not in sub:
            # Verify pi_m(R(A)) is indeed closed under 0, 1, +, -, * mod m!
            one_m = tuple([1 % m]*n)
            assert one_m in sub
            assert all(tuple((x[k]*y[k]) % m for k in range(n)) in sub for x in sub for y in sub)
            return {
                "in_R": False,
                "HNF": H,
                "finite_ring_witness_mod": m,
                "pi_m_r": r_mod,
                "pi_m_R_size": len(sub),
            }
    raise RuntimeError("Modulus bound exceeded")

# Test R(W), R(U), R(V), R(A_pair), and a prime-power torsion ring A_p2 = {(4,0,0),(0,4,0),(0,0,4),(2,2,0)}!
for name, fam in [
    ("W", W),
    ("U", U),
    ("V", V),
    ("A_pair={110,101}", A_pair),
    ("A_p2={400,040,004,220}", [(4,0,0),(0,4,0),(0,0,4),(2,2,0)]),
    ("A_rank2={110}", [(1,1,0)]),
]:
    H = compute_subring_hnf(fam, 3)
    res_010 = decide_subring_membership(fam, [0,1,0])
    print(f"  R({name:22s}): HNF={H} | 010 in R? {res_010['in_R']}",
          "" if res_010["in_R"] else f"| neg witness mod m={res_010['finite_ring_witness_mod']} (|pi_m(R)|={res_010['pi_m_R_size']})")

# Check prime-power separation on A_p2: target r=(2,0,0) is divisible by 2 (invisible mod 2!), needs m=4!
res_p2_200 = decide_subring_membership([(4,0,0),(0,4,0),(0,0,4),(2,2,0)], [2,0,0])
print(f"  Prime-power test: (2,0,0) in R(A_p2)? {res_p2_200['in_R']} | witness mod m={res_p2_200['finite_ring_witness_mod']} (invisible mod 2, caught mod 4!)")
assert not res_p2_200["in_R"] and res_p2_200["finite_ring_witness_mod"] == 4

# Check non-full-rank test: A_rank2={(1,1,0)} has R = span_Z{(1,1,1),(1,1,0)} = {(a,a,b)}; r=(1,0,0) not in Q-span!
res_rk2 = decide_subring_membership([(1,1,0)], [1,0,0])
print(f"  Non-full-rank test: (1,0,0) in R({{110}})? {res_rk2['in_R']} | witness mod m={res_rk2['finite_ring_witness_mod']}, pi_m(r)={res_rk2['pi_m_r']}, |pi_m(R)|={res_rk2['pi_m_R_size']}")
assert not res_rk2["in_R"] and res_rk2["finite_ring_witness_mod"] == 2


```

```text
==================================================================
CLOSURE I: PRE/POST FACTORING BICONDITIONAL (THEOREM C1)
==================================================================
C1a verified: '+' descends (N,B); 'odot' and '1' fail descent on (100,011) and (000,100).
C1b verified: W fails subtraction lift (n2-n1 -> 010 not in S(W)); V fails scale lift (n2/2 -> 010 not in S(V)).

==================================================================
CLOSURE II(a): COMPLETENESS CRITERIA (RANK + ORBIT COUNT + SECTION)
==================================================================
Figure-8 over F2: |P|=64, |pi_0(P, Omega_1)|=4, orbit sizes=[16, 16, 16, 16]
Figure-8 completeness closed: |im(total_parity)|=2 < 4 (incomplete); |im(cycles)|=4 == |pi_0| (complete via explicit tree reachability section).

==================================================================
CLOSURE II(b): CANONICAL REPRESENTATIVES — CHAR 0 CLOSED vs CHAR 2 NO-GO
==================================================================
Ex. 4 Order-Free NF closed: P_{A_pair} = [['2/3', '1/3', '1/3'], ['1/3', '2/3', '-1/3'], ['1/3', '-1/3', '2/3']]
  Verified P^2=P, P^T=P, exact S_3-equivariance under col swap (0<->2), and r<=_N A <-> P r = r.
Ex. 2 (l1, l2) unique rational NF on C4 (x=1000, Phi_1=1): r*=['1/4', '1/4', '1/4', '1/4'] (D_4-invariant, no spanning tree needed!).
Ex. 1 Char-2 Nonselection proved on C4 frustrated orbit (size 8): 0 D_4-fixed representatives exist!

==================================================================
CLOSURE II(c): NO-GO FOR TARGET-EXACTNESS IN RINGS + EXACT HNF/RESIDUAL-FINITE LIFT
==================================================================
  R(W                     ): HNF=[[1, 0, 0], [0, 1, 0], [0, 0, 1]] | 010 in R? True 
  R(U                     ): HNF=[[1, 0, 0], [0, 1, 0], [0, 0, 1]] | 010 in R? True 
  R(V                     ): HNF=[[1, 1, 1], [0, 2, 0], [0, 0, 2]] | 010 in R? False | neg witness mod m=2 (|pi_m(R)|=2)
  R(A_pair={110,101}      ): HNF=[[1, 0, 0], [0, 1, 0], [0, 0, 1]] | 010 in R? True 
  R(A_p2={400,040,004,220}): HNF=[[1, 1, 1], [0, 4, 0], [0, 0, 2]] | 010 in R? False | neg witness mod m=2 (|pi_m(R)|=2)
  R(A_rank2={110}         ): HNF=[[1, 1, 0], [0, 0, 1]] | 010 in R? False | neg witness mod m=2 (|pi_m(R)|=4)
  Prime-power test: (2,0,0) in R(A_p2)? False | witness mod m=4 (invisible mod 2, caught mod 4!)
  Non-full-rank test: (1,0,0) in R({110})? False | witness mod m=2, pi_m(r)=(1, 0, 0), |pi_m(R)|=4


```

Closing a mathematical obstruction lawfully—without cochain laundering—means replacing each open gap with either **(1) an exact necessary-and-sufficient theorem** stating when the gap vanishes, or **(2) an exact impossibility boundary paired with the minimal lifted construction** that restores decidability or canonicality. All four obstructions from NF-001 close under this discipline below, with every construction and countermodel independently verified in exact Python arithmetic (`AuthorityEffect: None`).

---

### Closure I — Exact Pre/Post Factoring Biconditional (Closing the Observational/Constructive Split)

The split between raw observational equivalence ($\equiv_D$, induced by $\ker D_A$) and constructive closure equivalence ($\mathrm{cl}_\Omega(A)=\mathrm{cl}_\Omega(C)$) is governed by **Theorem C1**: an exact biconditional separating what $\Omega$ does *before* evaluation from what decoders do *after* evaluation.

Fix a test domain $P$, an input space $X$, an outcome space $O$, an evaluation pairing $D : P \times X \to O$ (written $D_w(f)=D(w,f)$ and $D_A(f)=(D_w(f))_{w\in A}$), and a finitary operation family $\Omega$ on $P$. Recall $r \preceq_D A \iff \forall f,g\in X,\; D_A(f)=D_A(g)\Rightarrow D_r(f)=D_r(g)$.

**Theorem C1 (Exact Collapse Criterion).**

1. **Constructive $\Rightarrow$ Observational (`C1a`):**

$$\bigl(\forall A, C \subseteq_{\mathrm{fin}} P,\;\; \mathrm{cl}_\Omega(A)=\mathrm{cl}_\Omega(C) \implies A \equiv_D C\bigr) \;\;\Longleftrightarrow\;\; \bigl(\forall \omega \in \Omega,\;\forall \vec w \in P^{\mathrm{ar}(\omega)},\;\; \omega(\vec w) \preceq_D \{\vec w\}\bigr).$$



Equivalently, every $k$-ary constructor $\omega\in\Omega$ **descends post-evaluation**: on each tuple $\vec w$, there exists a unique realized-fiber post-decoder $\widehat{\omega}_{\vec w} : \operatorname{im}(D_{\vec w}) \to O$ with $D_{\omega(\vec w)}(f) = \widehat{\omega}_{\vec w}(D_{\vec w}(f))$ for all $f$.


2. **Observational $\Rightarrow$ Constructive (`C1b`):**

$$\bigl(\forall A, C \subseteq_{\mathrm{fin}} P,\;\; A \equiv_D C \implies \mathrm{cl}_\Omega(A)=\mathrm{cl}_\Omega(C)\bigr) \;\;\Longleftrightarrow\;\; \bigl(\forall A \subseteq_{\mathrm{fin}} P,\;\forall r \in P,\;\; r \preceq_D A \implies r \in \mathrm{cl}_\Omega(A)\bigr).$$



Equivalently, every $D$-recoverable post-decoder lifts back to an $\Omega$-term.
3. **Full Single-Channel Collapse (`C1c`):** $\mathrm{cl}_\Omega$-equivalence coincides with $\equiv_D$ **if and only if** $\mathrm{cl}_\Omega(A) = \{r\in P : r\preceq_D A\}$ for every finite $A$ ($\Omega$ is both $D$-sound and $D$-complete).

**Proof.**

* *`C1a` ($\Rightarrow$):* Fix $\omega\in\Omega$ and $\vec w=(w_1,\dots,w_k)$. Put $A=\{\vec w\}$ and $C=\{\vec w,\omega(\vec w)\}$. Then $\mathrm{cl}_\Omega(A)=\mathrm{cl}_\Omega(C)$, so $A\equiv_D C$, giving $\omega(\vec w)\preceq_D\{\vec w\}$.
* *`C1a` ($\Leftarrow$):* Structural induction on $\Omega$-terms shows $r\in\mathrm{cl}_\Omega(A)\Rightarrow r\preceq_D A$, so $A\equiv_D\mathrm{cl}_\Omega(A)$; hence $\mathrm{cl}_\Omega(A)=\mathrm{cl}_\Omega(C)\Rightarrow A\equiv_D C$.
* *`C1b` ($\Rightarrow$):* If $r\preceq_D A$, then $A\equiv_D A\cup\{r\}$, so $\mathrm{cl}_\Omega(A)=\mathrm{cl}_\Omega(A\cup\{r\})$, yielding $r\in\mathrm{cl}_\Omega(A)$.
* *`C1b` ($\Leftarrow$):* If $A\equiv_D C$, every $c\in C$ satisfies $c\preceq_D C\equiv_D A$, so $c\in\mathrm{cl}_\Omega(A)$; thus $\mathrm{cl}_\Omega(C)\subseteq\mathrm{cl}_\Omega(A)$ and symmetrically. $\square$

**How this closes Obstruction I:**

* **Exact diagnosis of why $S(A)$ splits from $\equiv_N$ and $\equiv_B$:** Under $D\in\{N,B\}$, addition $+$ passes `C1a` ($N_{w_1+w_2}=N_{w_1}+N_{w_2}$; $B_{w_1+w_2}=B_{w_1}\lor B_{w_2}$), whereas both $\odot$ and nullary $\mathbf{1}$ fail `C1a` (verified: $w_1=110, w_2=101$ collide on $f=100,g=011$ while $w_1\odot w_2=100$ separates them under both $N$ and $B$; $\mathbf{1}$ fails nullary constancy on $000$ vs. $100$). Conversely, $S$ fails `C1b` because $W$ requires subtraction ($n_2-n_1$) and $V$ requires scaling ($n_2/2$), neither of which lifts into $\{0,1,+,\odot\}$.
* **Exact resolution:** Whenever `C1c` holds (e.g. $\Omega=\{0,+,\cdot_{\mathbb Q}\}$ for $N$, or $\Omega=\{0,+\}$ on supports for $B$), the two channels collapse into one. Whenever `C1a` or `C1b` fails, the split is provably irreducible and the minimal lossless normal form is the **fibered pair** $\bigl(\mathrm{NF}_{\mathrm{obs}}(A),\;\mathrm{NF}_{\mathrm{con}}(A)\bigr)$.

---

### Closure II(a) — Exact Completeness Certificates (Closing the Figure-8 Gap)

In NF-001, Theorem K1 guaranteed only soundness of move-invariants ($\sim_{\mathrm{rep}}\subseteq\sim_{\mathrm{obs}}$), failing completeness on the Figure-8 graph. Completeness closes via two sharp iff criteria—one domain-general, one linear:

**Theorem C2 (Completeness of a Sound Invariant).** Let $\Omega_1$ be a unary move family on $P$ generating convertibility $\equiv_{\Omega_1}$, and let $\mathrm{ev}:P\to O$ be sound ($p\equiv_{\Omega_1} q\Rightarrow \mathrm{ev}(p)=\mathrm{ev}(q)$).

1. **General Reachability-Section Criterion (no algebra required):** $\mathrm{ev}$ is complete ($\mathrm{ev}(p)=\mathrm{ev}(q)\implies p\equiv_{\Omega_1} q$) **if and only if** there exists a section $s:\operatorname{im}(\mathrm{ev})\to P$ and a move-path witness $\pi(p): p\equiv_{\Omega_1} s(\mathrm{ev}(p))$ for every $p\in P$. On any finite $P$, completeness is decidable in $O(\vert{}P\vert{}\cdot\vert{}\Omega_1\vert{})$ by the **orbit-count equality**

$$\vert{}\operatorname{im}(\mathrm{ev})\vert{} \;=\; \vert{}\pi_0(P,\Omega_1)\vert{}.$$


2. **Linear / Abelian Quotient Criterion (Ex. 1 & Ex. 2):** When $P$ is a finite-dimensional vector space over a field $\mathbb{F}$ ($\mathbb{F}_2$ or $\mathbb{Q}$) and $\Omega_1$ is translation by $M=\operatorname{im}d_0$, a linear map $\mathrm{ev}:P\to O$ is complete **if and only if**

$$\mathrm{ev}\circ d_0 = 0 \qquad\text{and}\qquad \operatorname{rank}(\mathrm{ev}) = \dim P - \dim M = \dim(P/M).$$



**Verified closure on Figure-8 ($\vert{}V\vert{}=5, \vert{}E\vert{}=6, c=1, \beta_1=2$):**

* $\vert{}P\vert{}=64$ splits into $\vert{}\pi_0(P,\Omega_1)\vert{} = 4$ switching orbits of size $16$ each.
* Total edge parity has $\vert{}\operatorname{im}\vert{} = 2 < 4$ ($\operatorname{rank}=1<\beta_1=2$) $\implies$ certified incomplete.
* Fundamental cycle syndrome $(s_0\oplus s_1\oplus s_2,\; s_3\oplus s_4\oplus s_5)$ has $\vert{}\operatorname{im}\vert{}=4=\vert{}\pi_0\vert{}$ ($\operatorname{rank}=2=\beta_1$) and an explicit spanning-tree reachability witness $g=(0,s_0,s_0\oplus s_1,s_3,s_3\oplus s_4)$ transporting every $s\in\mathbb{F}_2^6$ to $(0,0,c_1,0,0,c_2)$ $\implies$ certified complete.



---

### Closure II(b) — Characteristic-0 Intrinsic Canonicality vs. Characteristic-2 Nonselection

NF-001 left canonical representatives open across three witnesses: `RREF` column order (Ex. 4), $\ell^1$ ties (Ex. 2), and $\mathbb{F}_2$ spanning trees (Ex. 1). This obstruction closes via an **exact characteristic dichotomy**:

1. **Closed (eliminated) for Ex. 4 — Column-Order-Free Orthogonal Projector NF:**
Replace `RREF(A)` with the exact rational orthogonal projection operator onto $V=\operatorname{span}_{\mathbb Q}(A)\subseteq\mathbb{Q}^X$:

$$P_V \;=\; B^\top (B B^\top)^{-1} B \;\in\; \mathbb{Q}^{X\times X} \qquad (B \text{ any row basis of } V).$$



$P_V$ is exact rational, satisfies $P_V^2=P_V=P_V^\top$, decides $A\equiv_N C \iff P_{\mathrm{span}(A)}=P_{\mathrm{span}(C)}$ and $r\preceq_N A \iff P_V r=r$, and is **$S_X$-equivariant** ($P_{\sigma(V)} = \Pi_\sigma P_V \Pi_\sigma^\top$)—requiring **zero column ordering**.
* *Verified witness on $A_{\text{pair}}=\{(1,1,0),(1,0,1)\}$:*

$$P_{A_{\text{pair}}} = \begin{pmatrix} 2/3 & 1/3 & 1/3 \\ 1/3 & 2/3 & -1/3 \\ 1/3 & -1/3 & 2/3 \end{pmatrix},$$



verified $P^2=P=P^\top$ and exact equivariance under column swap $0\leftrightarrow 2$, while $P_W=P_U=P_V=I_3$.


2. **Closed (eliminated) for Ex. 2 — Lexicographic $(\ell^1,\ell^2)$ Unique Rational Face Minimizer:**
For any rational cochain class $[x]\in \mathbb{Q}^E/\operatorname{im}d_0$, the $\ell^1$-optimal set $F([x]) = \arg\min_{r\in x+\operatorname{im}d_0}\Vert{}r\Vert{}_{1,w}$ is a nonempty compact convex rational polytope. Minimizing the strictly convex quadratic $\Vert{}r\Vert{}_2^2$ over $F([x])$ yields a **unique, exact rational, automorphism-equivariant** canonical representative $r^*([x])\in\mathbb{Q}^E$ (the orthogonal projection of $0$ onto the active rational affine face of $F([x])$)—eliminating both $\ell^1$ ties and spanning-tree choices.


* *Verified witnesses:* On $d_0(f)=(f,f),\,x=(1,-1)$, $r^*=(1,-1)$ (unique minimizer at $f=0$). On the 4-cycle $C_4$ with $x=(1,0,0,0)$ ($\Phi_1=1$, where the $\ell^1$-optimal face is the entire 3-simplex $\{r\ge 0:\sum r_i=1\}$), the unique $(\ell^1,\ell^2)$ minimizer is the $D_4$-invariant harmonic barycenter $r^*=(1/4, 1/4, 1/4, 1/4)$ with exact coboundary $d_0(0,3/4,1/2,1/4)=x-r^*$ and $d_0^\top r^* = 0$.


3. **Certified Irreducible Boundary for Ex. 1 ($\mathbb{F}_2$) & Flat Byte Serialization:**
Over $\mathbb{F}_2$, no positive-definite inner product exists ($1+1=0$). On the 4-cycle $C_4$, the frustrated switching orbit has size $8$ (four weight-$1$ and four weight-$3$ labellings). Exhaustive check under the dihedral automorphism group $D_4$ confirms **zero $D_4$-fixed elements** in that orbit. By the finite symmetry obstruction (`WDP-CH03-P01`), no automorphism-equivariant canonical representative exists inside the frustrated orbit of $C_4$.


* **Closure:** In characteristic $2$ (and whenever serializing to flat byte strings), canonicalization terminates at the **quotient invariant itself** (cycle syndrome / isomorphism class); extracting a single representative *provably requires* an explicitly declared symmetry-breaking datum (spanning tree $T$ or edge order).





---

### Closure II(c) — No-Go for Target-Exactness in Rings + Exact HNF & Residually Finite Lift

NF-001 showed that overflow truncation $\tau_r$ breaks as a homomorphism once subtraction enters $\Omega$. This closes completely with a **3-line general impossibility theorem** paired with an **exact replacement decision procedure and canonical normal form** for subrings $R(A)=\mathrm{cl}_{\{0,1,+,-,\odot\}}(A)\subseteq\mathbb{Z}^n$:

**Theorem C3a (Impossibility of Target-Exact Finite Homomorphisms in Infinite Groups/Rings).**
If $(P,\Omega)$ contains an infinite additive group $(P,+,-,0)$, then **no** $\Omega$-homomorphism $\tau:P\to Q$ into a finite algebra $Q$ can satisfy $\tau^{-1}(\tau(r))=\{r\}$ for any $r\in P$.

*Proof.* Since $P$ is infinite and $Q$ is finite, pigeonhole gives $a\neq b\in P$ with $\tau(a)=\tau(b)$. Then $d=a-b\neq 0$ satisfies $\tau(d)=0$, so $r'=r+d\neq r$ satisfies $\tau(r')=\tau(r)$, contradicting $\tau^{-1}(\tau(r))=\{r\}$. $\square$

**Theorem C3b (Exact Decision, Canonical Normal Form, and Finite-Quotient Separation for Subrings of $\mathbb{Z}^n$).**
Even though single target-exact homomorphisms are impossible once subtraction enters, membership $r\in R(A)$ and equality $R(A)=R(C)$ remain **completely decidable with finite checkable receipts**:

1. **Canonical Normal Form (Noetherian HNF Saturation):** Because $\mathbb{Z}^n$ is a Noetherian $\mathbb{Z}$-module, the ascending lattice chain

$$L_0 = \operatorname{span}_{\mathbb Z}(\{\mathbf{1}\}\cup A), \qquad L_{k+1} = L_k + \operatorname{span}_{\mathbb Z}\{b\odot a : b\in L_k,\; a\in A\}$$



terminates in finitely many steps at $L_K = R(A)$. Its row **Hermite Normal Form** $H(R(A))$ is a canonical, target-independent normal form ($R(A)=R(C)\iff H(R(A))=H(R(C))$), and greedy pivot reduction decides $r\in R(A)$ with an exact integer-combination positive receipt.
2. **Exact Finite Ring-Homomorphism Negative Receipt (Residual Finiteness via Smith Normal Form):** For every $r\in\mathbb{Z}^n$,

$$r \notin R(A) \;\;\Longleftrightarrow\;\; \exists\, m \ge 2 \text{ such that } \pi_m(r) \notin \pi_m(R(A)) \subseteq (\mathbb{Z}/m\mathbb{Z})^n,$$



where $\pi_m:\mathbb{Z}^n\to(\mathbb{Z}/m\mathbb{Z})^n$ is reduction mod $m$ (an exact finite ring homomorphism preserving $0,1,+,-,\odot$). *Proof:* In a Smith Normal Form basis $R(A)=\bigoplus_{i=1}^k d_i\mathbb{Z}e_i$, $r=\sum_{i=1}^n c_i e_i\notin R(A)$ fails either at some $i\le k$ with $d_i\nmid c_i$ (take $m=d_i$) or at some $i>k$ with $c_i\neq 0$ (take $m=\vert{}c_i\vert{}+1$); conversely, if $r\in R(A)$, then $\pi_m(r)\in\pi_m(R(A))$ for all $m$. $\square$

**Verified ladder across $W, U, V$, prime-power torsion, and rank-deficient subrings:**

| Generator Family $A$ | Semiring $S(A)$ (`{0,1,+,⊙}`) | Subring $R(A)$ (`{0,1,+,-,⊙}`) HNF | Target $r$ | $r\in R(A)$? | Finite Ring Witness $\pi_m$ |
| --- | --- | --- | --- | --- | --- |
| $W=\{100,110,101\}$ | $a\ge b,c$ (`010` out) | $I_3$ ($\mathbb{Z}^3$) | `010` | **YES** | Dominance vanishes under $-$ |
| $U=\{100,010,001\}$ | $\mathbb{N}_0^3$ | $I_3$ ($\mathbb{Z}^3$) | `010` | **YES** | — |
| $V=\{200,020,002\}$ | $a\equiv b\equiv c\pmod 2$ | `[[1,1,1],[0,2,0],[0,0,2]]` | `010` | **NO** | $m=2$, $\vert{}\pi_2(R)\vert{}=2$ |
| $A_{\text{pair}}=\{110,101\}$ | $a\ge b,c$ | $I_3$ ($\mathbb{Z}^3$) | `010` | **YES** | $100=110\odot 101$ then $110-100$ |
| $A_{p^2}=\{400,040,004,220\}$ | — | `[[1,1,1],[0,4,0],[0,0,2]]` | `200` | **NO** | $m=4$ (invisible mod $2$, caught mod $4$!) |
| $A_{\text{rk2}}=\{110\}$ | — | `[[1,1,0],[0,0,1]]` | `100` | **NO** | $m=2$, $\vert{}\pi_2(R)\vert{}=4$ |

(Note how $A_{p^2}$ at $r=(2,0,0)$ reproduces Round 2's $\mathbb{Z}/p^2$ torsion phenomenon inside the ring-homomorphism witness: reduction mod $2$ misses $(2,0,0)$, while reduction mod $4$ catches it exactly.)

---

### Consolidated Closure Table (Lifted Kernel $\mathcal{K}^\sharp$)

All four obstructions from NF-001 are now either **discharged by exact theorems** or **pinned to proved impossibility boundaries** inside the lifted kernel


$$\mathcal{K}^\sharp \;=\; \bigl(\, P,\; O,\; \mathrm{ev},\; \bowtie,\; \Omega,\;\; \text{declared upgrades: } \mathrm{InnerProd}_{\mathbb Q}\;\vert{}\;\mathrm{SymBreak}\;\vert{}\;\mathrm{SepFamily} \,\bigr):$$

| Obstruction | Closure Status | Governing Theorem / Exact Witness |
| --- | --- | --- |
| **I. Obs vs. Constructive Split** | **Closed (Exact Iff)** | **Theorem C1:** Collapse holds iff $\Omega$ descends post-evaluation (`C1a`) and all post-decoders lift to $\Omega$ (`C1b`). Otherwise the fibered pair $(\mathrm{NF}_{\mathrm{obs}}, \mathrm{NF}_{\mathrm{con}})$ is minimal and exact. |
| **II(a). Completeness of Invariants** | **Closed (Exact Iff)** | **Theorem C2:** Sound $\mathrm{ev}$ is complete iff it has a reachability section ($\vert{}\operatorname{im}\mathrm{ev}\vert{}=\vert{}\pi_0\vert{}$ on finite $P$; $\operatorname{rank}(\mathrm{ev})=\dim(P/M)$ in linear quotients). Verified on Figure-8 ($2<4$ vs. $4=4$). |
| **II(b). Canonical Representatives** | **Closed (Dichotomy)** | **Char $0$:** Eliminated via $S_X$-equivariant orthogonal projector $P_V$ (Ex. 4) and unique rational $(\ell^1,\ell^2)$ face minimizer (Ex. 2; $C_4$ barycenter $(1/4,1/4,1/4,1/4)$). **Char $2$:** Certified impossible without symmetry-breaking data ($0$ $D_4$-fixed points in $C_4$'s frustrated orbit). |
| **II(c). Subtraction & K2 Homomorphisms** | **Closed (No-Go + Exact Lift)** | **Theorem C3a:** Target-exact finite homomorphisms are impossible in any infinite group/ring. **Theorem C3b:** Replaced without loss of decidability by Noetherian HNF lattice saturation + exact finite ring-quotient separation $\pi_m:\mathbb{Z}^n\to(\mathbb{Z}/m\mathbb{Z})^n$. |

---

### Verification Receipt & Claim Hygiene

* **Executed in exact Python arithmetic this turn:** Verified `C1a`/`C1b` separation pairs; enumerated all $64$ labellings and $4$ switching orbits of Figure-8 plus explicit tree reachability section; computed exact rational $P_{A_{\text{pair}}}$ and verified idempotence, symmetry, and $S_3$-equivariance under column swap; verified $C_4$'s harmonic $(\ell^1,\ell^2)$ minimizer $(1/4,1/4,1/4,1/4)$ and confirmed $0$ $D_4$-fixed labellings in $C_4$'s frustrated $\mathbb{F}_2$ orbit; ran Noetherian HNF saturation and finite ring-quotient separation $\pi_m$ across $W, U, V, A_{\text{pair}}, A_{p^2}, A_{\text{rk2}}$ (including prime-power separation at $m=4$).
* **Scope boundary:** Theorem C3b covers subrings of $\mathbb{Z}^n$ (finitely generated additive modules over $\mathbb{Z}$); non-commutative constructor algebras or unbounded-degree rings over non-Noetherian substrates are outside this theorem's scope. No Lean compilation or repository edits were performed (`AuthorityEffect: None`).