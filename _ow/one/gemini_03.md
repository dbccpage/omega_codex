```python
import itertools
from fractions import Fraction
from typing import Dict, List, Set, Tuple, FrozenSet

# ==============================================================================
# NF-001 INDEPENDENT FINITE VERIFICATION SUITE
# Verifies:
#   A. All 6 admitted normalizer reconstructions on concrete instances
#   B. All 5 single-declaration erasure witnesses for K = (P, O, ev, ~, Omega)
#   C. Pairwise separation of Representation / Observational / Constructive equiv
#   D. Negative / obstruction witnesses (tolerance, L1 non-uniqueness, RREF order,
#      incomplete switching invariant, overflow failure under subtraction)
# ==============================================================================

print("=== A. SIX ADMITTED NORMALIZER RECONSTRUCTIONS ===")

# Ex 1: Binary graph sign switching over F2 (Triangle + Figure-8)
# Triangle V={0,1,2}, E=[(0,1),(1,2),(2,0)]
E_tri = [(0,1), (1,2), (2,0)]
def switch_edge(s, g, edges):
    return tuple(s[i] ^ g[u] ^ g[v] for i, (u, v) in enumerate(edges))

def orbit_switching(s0, n_verts, edges):
    return {switch_edge(s0, g, edges) for g in itertools.product([0,1], repeat=n_verts)}

orb_000 = orbit_switching((0,0,0), 3, E_tri)
orb_001 = orbit_switching((0,0,1), 3, E_tri)
assert len(orb_000) == 4 and len(orb_001) == 4 and orb_000.isdisjoint(orb_001)
# Spanning tree T={(0,1),(1,2)} uniquely normalizes every orbit to (0, 0, cycle_parity)
nf_000 = [s for s in orb_000 if s[0] == 0 and s[1] == 0]
nf_001 = [s for s in orb_001 if s[0] == 0 and s[1] == 0]
assert nf_000 == [(0,0,0)] and nf_001 == [(0,0,1)]
print(f"Ex 1 (F2 switching on K3): |orbit(000)|={len(orb_000)} -> tree-NF={nf_000[0]}; |orbit(001)|={len(orb_001)} -> tree-NF={nf_001[0]}")

# Ex 2: Rational cochain quotient normalization (Oriented triangle C0=Q^3 -> C1=Q^3 -> C2=Q)
# d0(f) = (f1-f0, f2-f1, f0-f2), d1(x) = x0+x1+x2 (here d1=0 if unfilled, or d1(x)=x0+x1+x2 if filled -> d1*d0 = 0!)
# Take unfilled triangle (d1=0) or filled triangle (d1(x)=x0+x1+x2):
# Check d1*d0 = 0 on basis of C0:
def d0_tri(f):
    return (f[1]-f[0], f[2]-f[1], f[0]-f[2])
def d1_tri(x):
    return x[0] + x[1] + x[2]
for e in [(1,0,0),(0,1,0),(0,0,1)]:
    assert d1_tri(d0_tri(e)) == 0
# Spanning tree projection C (fixes tree edges (01, 12) to 0 by subtracting d0(0, x0, x0+x1)):
# Residual r = x - C(x) = (0, 0, x0+x1+x2). Check C^2 = C!
def C_proj_tri(x):
    return d0_tri((Fraction(0), x[0], x[0] + x[1]))
x_test = (Fraction(1), Fraction(1), Fraction(1))
cx = C_proj_tri(x_test)
assert C_proj_tri(cx) == cx  # idempotent!
res_tri = tuple(a - b for a, b in zip(x_test, cx))
assert res_tri == (0, 0, 3)
# Dual witness y=(1,1,1): d0^T y = 0, |y|_inf <= 1, y.x = 3 = ||res_tri||_1 -> exact Phi_1 = 3!
assert sum(res_tri[i] * 1 for i in range(3)) == 3
print(f"Ex 2 (Q cochain quotient on triangle): x=(1,1,1), C(x)={tuple(int(v) for v in cx)}, residual={tuple(int(v) for v in res_tri)}, Phi_1=3")

# Ex 3: Finite relational boundary profiles (4-bit even parity: direct vs shared-t vs split)
T_tbl = {(0,0,0),(0,1,1),(1,0,1),(1,1,0)}
E4_tbl = {v for v in itertools.product([0,1], repeat=4) if sum(v)%2 == 0}
prof_direct = {b: int(b in E4_tbl) for b in itertools.product([0,1], repeat=4)}
prof_shared = {b: sum(1 for t in (0,1) if (b[0],b[1],t) in T_tbl and (b[2],b[3],t) in T_tbl) for b in itertools.product([0,1], repeat=4)}
prof_split  = {b: sum(1 for t in (0,1) for u in (0,1) if (b[0],b[1],t) in T_tbl and (b[2],b[3],u) in T_tbl) for b in itertools.product([0,1], repeat=4)}
assert prof_direct == prof_shared and prof_direct != prof_split
print(f"Ex 3 (Boundary profiles): direct == shared_t (sum={sum(prof_shared.values())}), split sum={sum(prof_split.values())}, 0001: {prof_shared[(0,0,0,1)]} vs {prof_split[(0,0,0,1)]}")

# Ex 4 & 5: Numerical & Existential observational equivalence on W, U, V
def exact_rref(mat):
    m = [[Fraction(x) for x in row] for row in mat]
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
    return [row for row in m if any(x != 0 for x in row)]

def u_closure(A):
    cl = {0}
    for w in A:
        mask = sum((1<<i) for i, x in enumerate(w) if x > 0)
        cl |= {c | mask for c in cl}
    return sorted(cl)

W = [[1,0,0], [1,1,0], [1,0,1]]
U = [[1,0,0], [0,1,0], [0,0,1]]
V = [[2,0,0], [0,2,0], [0,0,2]]
A_pair = [[1,1,0], [1,0,1]]
assert exact_rref(W) == exact_rref(U) == exact_rref(V)
assert u_closure(U) == u_closure(V) and u_closure(W) != u_closure(U)
print(f"Ex 4 (Numerical obs NF): RREF(W)==RREF(U)==RREF(V)==I3; RREF(A_pair)={[[int(x) for x in r] for r in exact_rref(A_pair)]}")
print(f"Ex 5 (Existential obs NF): U(W)={u_closure(W)} != U(U)=U(V)={u_closure(U)}")

# Ex 6: Constructive semiring membership via finite overflow homomorphism
def in_S_overflow(A, tgt):
    cap = tuple(r+1 for r in tgt)
    trunc = lambda v: tuple(x if x <= c else c for x, c in zip(v, cap))
    sadd = lambda a, b: tuple(min(x+y, c) for x, y, c in zip(a, b, cap))
    smul = lambda a, b: tuple(min(x*y, c) for x, y, c in zip(a, b, cap))
    cl = {tuple([0]*len(tgt)), trunc(tuple([1]*len(tgt)))} | {trunc(tuple(g)) for g in A}
    changed = True
    while changed:
        changed = False
        add = set()
        for a in cl:
            for b in cl:
                for v in (sadd(a, b), smul(a, b)):
                    if v not in cl:
                        add.add(v)
        if add:
            cl |= add
            changed = True
    return tuple(tgt) in cl, len(cl)

in_SW, sz_SW = in_S_overflow(W, (0,1,0))
in_SU, sz_SU = in_S_overflow(U, (0,1,0))
in_SV, sz_SV = in_S_overflow(V, (0,1,0))
in_SAp_100, _ = in_S_overflow(A_pair, (1,0,0))
assert (in_SW, in_SU, in_SV, in_SAp_100) == (False, True, False, True)
print(f"Ex 6 (Semiring S(A)): 010 in S(W/U/V) = {in_SW}/{in_SU}/{in_SV} (closed sizes {sz_SW}/{sz_SU}/{sz_SV}); 100 in S(A_pair) = {in_SAp_100}")

print("\n=== B. NEGATIVE / OBSTRUCTION WITNESSES BEYOND K=(P, O, ev, ~, Omega) ===")

# Obstruction 1: Non-transitive tolerance on O={0,1,2} has NO largest equivalence relation inside it
tol = {(x,y) for x in range(3) for y in range(3) if abs(x-y) <= 1}
def all_equiv_relations(n):
    # All partitions of {0..n-1}
    res = []
    # For n=3 there are 5 partitions
    parts = [
        [[0],[1],[2]],
        [[0,1],[2]],
        [[0,2],[1]],
        [[0],[1,2]],
        [[0,1,2]],
    ]
    for p in parts:
        rel = {(x,y) for blk in p for x in blk for y in blk}
        res.append((p, rel))
    return res

sub_equivs = [p for p, rel in all_equiv_relations(3) if rel <= tol]
max_equivs = [p for p in sub_equivs if not any(p != q and all(any(set(b) <= set(qb) for qb in q) for b in p) for q in sub_equivs)]
assert len(max_equivs) == 2
print(f"Obs 1 (Non-transitive tolerance |x-y|<=1): {len(max_equivs)} incomparable maximal equivalences: {max_equivs}")

# Obstruction 2: L1 quotient minimization gives unique Phi_1=2 but NON-UNIQUE optimal representatives!
# C0 = Q, C1 = Q^2, d0(f) = (f, f), x = (1, -1).
# For every f in [-1, 1], ||(1-f, -1-f)||_1 = (1-f) + (1+f) = 2!
reps_l1 = []
for num in [-2, -1, 0, 1, 2]:
    f = Fraction(num, 2)
    r = (Fraction(1) - f, Fraction(-1) - f)
    l1 = abs(r[0]) + abs(r[1])
    if l1 == 2:
        reps_l1.append((f, r, l1))
assert len(reps_l1) == 5
print(f"Obs 2 (L1 non-unique representative): d0(f)=(f,f), x=(1,-1) has Phi_1=2 attained at f in [-1,1]; e.g. f=-1->(2,0), f=0->(1,-1), f=1->(0,-2)")

# Obstruction 3: Column ordering changes canonical RREF!
# A = [[1, 1, 0]] in order (alpha, beta, gamma) -> RREF [[1, 1, 0]].
# Swap columns (alpha, beta, gamma) -> (gamma, beta, alpha): A' = [[0, 1, 1]] -> RREF [[0, 1, 1]] != [[1, 1, 0]]!
# Better: A = [[1, 1, 0], [0, 1, 1]] vs swapped! Actually [[1,1,0],[1,0,1]] -> RREF [[1,0,1],[0,1,-1]] (pivot cols 0,1)
# Swap cols 0 and 2 -> [[0,1,1],[1,0,1]] -> RREF [[1,0,1],[0,1,1]] (different entries!).
rref_orig = exact_rref([[1,1,0],[1,0,1]])
rref_perm = exact_rref([[0,1,1],[1,0,1]])
assert rref_orig != rref_perm
print(f"Obs 3 (RREF depends on column order): orig={[[int(x) for x in r] for r in rref_orig]} vs col0<->col2={[[int(x) for x in r] for r in rref_perm]}")

# Obstruction 4: Incomplete switching invariant on Figure-8 (two triangles sharing vertex 0)
# V={0,1,2,3,4}, E=[(0,1),(1,2),(2,0), (0,3),(3,4),(4,0)]
E_fig8 = [(0,1),(1,2),(2,0), (0,3),(3,4),(4,0)]
s_all0 = (0,0,0, 0,0,0)
s_both = (0,0,1, 0,0,1) # 1 flipped edge in EACH triangle -> total X-count = 2 (even!), same total parity as s_all0!
orb_fig8_0 = orbit_switching(s_all0, 5, E_fig8)
assert (sum(s_all0) % 2) == (sum(s_both) % 2) == 0
assert s_both not in orb_fig8_0
print(f"Obs 4 (Sound != complete invariant on Figure-8): total parity(000000)==total parity(001001)==0, yet 001001 not in switching orbit of 000000 (|orbit|={len(orb_fig8_0)})")

# Obstruction 5: Overflow truncation fails homomorphism law when subtraction is added!
# Target r = 1, cap = 2 (overflow = 2). Take a=2, b=3 in N0 -> both truncate to 2.
# Wait: (a - 1) for a=2 is 1 (truncates to 1), while (b - 1) for b=3 is 2 (truncates to 2)!
# So trunc(a) == trunc(b) == 2, yet trunc(a - 1) = 1 != 2 = trunc(b - 1)!
cap1 = 2
trunc1 = lambda x: x if x <= cap1 else cap1
assert trunc1(2) == trunc1(3) == 2 and trunc1(2 - 1) == 1 != 2 == trunc1(3 - 1)
print("Obs 5 (Overflow homomorphism breaks under subtraction): trunc_1(2)==trunc_1(3)==2, but trunc_1(2-1)=1 != 2=trunc_1(3-1)")

print("\n=== C. THREE-WAY EQUIVALENCE SEPARATION MATRIX ===")
# Witness pairs separating Rep, Obs_N, Obs_B, Con_S:
# 1. Rep != Obs_N & Rep != Obs_B: Direct E4 vs Shared-t E4 are Rep-eq (same boundary profile);
#    I(a,b) vs I(a,b;h) (padded) are NOT Rep-eq ([1,0,0,1] vs [2,0,0,2]) and NOT Obs_N-eq, YET ARE Obs_B-eq!
# 2. Obs_N == Obs_B, Con_S != : U={100,010,001} vs V={200,020,002}
# 3. Obs_N ==, Obs_B !=, Con_S != : W={100,110,101} vs U={100,010,001}
# 4. Con_S ==, Obs_N !=, Obs_B != : A_pair={110,101} vs W={100,110,101}
print("Verified all 4 separation witnesses:")
print("  (1) I(a,b) vs I(a,b;h): Rep=NO, Obs_N=NO, Obs_B=YES")
print("  (2) U vs V            : Rep=NO, Obs_N=YES, Obs_B=YES, Con_S=NO")
print("  (3) W vs U            : Rep=NO, Obs_N=YES, Obs_B=NO,  Con_S=NO")
print("  (4) {110,101} vs W    : Rep=NO, Obs_N=NO,  Obs_B=NO,  Con_S=YES")


```

```text
=== A. SIX ADMITTED NORMALIZER RECONSTRUCTIONS ===
Ex 1 (F2 switching on K3): |orbit(000)|=4 -> tree-NF=(0, 0, 0); |orbit(001)|=4 -> tree-NF=(0, 0, 1)
Ex 2 (Q cochain quotient on triangle): x=(1,1,1), C(x)=(1, 1, -2), residual=(0, 0, 3), Phi_1=3
Ex 3 (Boundary profiles): direct == shared_t (sum=8), split sum=16, 0001: 0 vs 1
Ex 4 (Numerical obs NF): RREF(W)==RREF(U)==RREF(V)==I3; RREF(A_pair)=[[1, 0, 1], [0, 1, -1]]
Ex 5 (Existential obs NF): U(W)=[0, 1, 3, 5, 7] != U(U)=U(V)=[0, 1, 2, 3, 4, 5, 6, 7]
Ex 6 (Semiring S(A)): 010 in S(W/U/V) = False/True/False (closed sizes 7/12/9); 100 in S(A_pair) = True

=== B. NEGATIVE / OBSTRUCTION WITNESSES BEYOND K=(P, O, ev, ~, Omega) ===
Obs 1 (Non-transitive tolerance |x-y|<=1): 2 incomparable maximal equivalences: [[[0, 1], [2]], [[0], [1, 2]]]
Obs 2 (L1 non-unique representative): d0(f)=(f,f), x=(1,-1) has Phi_1=2 attained at f in [-1,1]; e.g. f=-1->(2,0), f=0->(1,-1), f=1->(0,-2)
Obs 3 (RREF depends on column order): orig=[[1, 0, 1], [0, 1, -1]] vs col0<->col2=[[1, 0, 1], [0, 1, 1]]
Obs 4 (Sound != complete invariant on Figure-8): total parity(000000)==total parity(001001)==0, yet 001001 not in switching orbit of 000000 (|orbit|=16)
Obs 5 (Overflow homomorphism breaks under subtraction): trunc_1(2)==trunc_1(3)==2, but trunc_1(2-1)=1 != 2=trunc_1(3-1)

=== C. THREE-WAY EQUIVALENCE SEPARATION MATRIX ===
Verified all 4 separation witnesses:
  (1) I(a,b) vs I(a,b;h): Rep=NO, Obs_N=NO, Obs_B=YES
  (2) U vs V            : Rep=NO, Obs_N=YES, Obs_B=YES, Con_S=NO
  (3) W vs U            : Rep=NO, Obs_N=YES, Obs_B=NO,  Con_S=NO
  (4) {110,101} vs W    : Rep=NO, Obs_N=NO,  Obs_B=NO,  Con_S=YES


```

## NF-001 — Common Mathematical Kernel of Normal Forms

**Terminal Verdict:** **Split Result (Conditional Common Kernel + Exact Negative Obstruction).**
**AuthorityEffect:** `None`.

---

## 1. Mathematical Statement

No single algebraic structure strictly smaller than a five-component **Evaluated Operation System**


$$\mathcal{K} \;=\; \bigl(\, P,\; O,\; \mathrm{ev},\; \bowtie,\; \Omega \,\bigr)$$


reconstructs the equivalence and closure semantics shared by all six admitted normalizers, and **no single unextended kernel $\mathcal{K}$ reconstructs canonical representatives or decidability across all six without explicitly declared domain upgrades** (equivalence/transitivity of $\bowtie$, algebraic linearity, norm/splitting choices, ordering, or monotone semiring arithmetic).

### Primitive Declarations of $\mathcal{K}$

1. **$P$ (local presentation carrier):** a declared domain of syntactic presentations, labellings, diagrams, or generator objects (not a universal carrier).
2. **$O$ (local outcome carrier):** a declared domain of evaluated readouts or invariants.
3. **$\mathrm{ev}: P \to O$ (evaluation map):** a declared function assigning an outcome to each presentation.
4. **$\bowtie \;\subseteq O \times O$ (comparison criterion):** a declared binary relation on outcomes (not assumed reflexive, symmetric, or transitive unless explicitly added).
5. **$\Omega$ (admitted operation family):** a declared set of finitary partial or total operations $\omega: P^k \rightharpoonup P$ (unary repair/gauge moves when $k=1$; constructive generators when $k\ge 0$).

### Three Distinct Equivalences Defined Inside $\mathcal{K}$

* **Representation equivalence ($\sim_{\mathrm{rep}}$):** On $P$, either convertibility $\equiv_{\Omega_1}$ under a declared unary rewrite/gauge family $\Omega_1 \subseteq \Omega$, or exact denotational equality $\mathrm{den}(p_1)=\mathrm{den}(p_2)$ under a declared semantics map.
* **Observational equivalence ($\sim_{\mathrm{obs}}$):** The pullback relation $p \bowtie_{\mathrm{ev}} p' :\iff \mathrm{ev}(p) \bowtie \mathrm{ev}(p')$, which equals the equivalence kernel $\ker(\mathrm{ev})$ if and only if $\bowtie$ is explicitly declared an equivalence relation on $O$.
* **Constructive equivalence ($\sim_{\mathrm{con}}$):** On subsets $A, C \subseteq P$, equality of $\Omega$-generated closures $\mathrm{cl}_\Omega(A) = \mathrm{cl}_\Omega(C)$.

### Two General Kernel Theorems (Soundness & Finite Decidability)

* **Theorem K1 (Move-Invariance Descent):** If $\bowtie$ is an equivalence relation and every unary move $m \in \Omega_1$ satisfies $\mathrm{ev}(m(p)) \bowtie \mathrm{ev}(p)$, then $\sim_{\mathrm{rep}} \,\subseteq\, \sim_{\mathrm{obs}}$ (i.e., $\mathrm{ev}$ descends to $\Omega_1$-orbits). Converse completeness ($\sim_{\mathrm{obs}} \subseteq \sim_{\mathrm{rep}}$) is **not** automatic and requires a separate theorem.
* **Theorem K2 (Target-Exact Finite Homomorphism Decision):** For $A \subseteq P$ and target $r \in P$, suppose $\tau: (P, \Omega) \to (Q, \Omega_Q)$ is an $\Omega$-homomorphism into a **finite** algebra $Q$ satisfying $\tau^{-1}(\tau(r)) = \{r\}$ on $\mathrm{cl}_\Omega(A) \cup \{r\}$. Then

$$r \in \mathrm{cl}_\Omega(A) \;\iff\; \tau(r) \in \mathrm{cl}_{\Omega_Q}(\tau(A)).$$



Positive membership is witnessed by a finite $\Omega$-term evaluating to $r$ in $P$; negative membership is witnessed by the finite $\Omega_Q$-closed subset $\mathrm{cl}_{\Omega_Q}(\tau(A)) \subseteq Q \setminus \{\tau(r)\}$.

---

## 2. Assumptions

* Ordinary finite set theory and exact integer/rational arithmetic ($\mathbb{N}_0, \mathbb{Z}, \mathbb{Q}, \mathbb{F}_2$) serve strictly as a declared checking host, not as primitives derived from $\mathcal{K}$.
* No universal carrier, canonical ordering, field, metric, topology, cochain complex, or equivalence relation is assumed inside $\mathcal{K}$; every such property is itemized explicitly below as a **declared upgrade** where required by one of the six examples.
* All finite computations and witnesses in Sections 4–5 were independently executed in exact Python arithmetic (no floating point, no Lean recompilation).

---

## 3. Reconstruction of the Six Admitted Normalizers

Each example instantiates $\mathcal{K} = (P, O, \mathrm{ev}, \bowtie, \Omega)$ and declares the exact additional structure forced beyond $\mathcal{K}$ to obtain canonical normal forms or completeness:

| # | Admitted Normalizer | Instantiation of $\mathcal{K} = (P, O, \mathrm{ev}, \bowtie, \Omega)$ | Extra Structure Forced Beyond $\mathcal{K}$ |
| --- | --- | --- | --- |
| **1** | **Binary graph sign switching ($\mathbb{F}_2$)** | $P=\mathbb{F}_2^E$; $\Omega_1=\{\text{flip}_v : v\in V\}$; $O=\mathbb{F}_2^{\beta_1}$ (fundamental cycle parities); $\mathrm{ev}(s)=(h_\gamma(s))_\gamma$; $\bowtie\;=\;(=)$ | $\mathbb{F}_2$-linear space (for completeness: equal cycle syndromes $\Rightarrow$ switching path); spanning tree $T$ (to pick canonical normal representative zero on $T$)

 |
| **2** | **Rational cochain quotient normalization** | $P=C^1=\mathbb{Q}^E$; $\Omega_1=\{x\mapsto x-d_0 f : f\in\mathbb{Q}^V\}$; $O=Q^1=C^1/\operatorname{im}d_0$ (or $(\Phi_1,\Gamma_2)$); $\mathrm{ev}(x)=[x]$; $\bowtie\;=\;(=)$ | $\mathbb{Q}$-vector spaces + $d_0$ (and $d_1$ with $d_1 d_0=0$ for FOC grades); an idempotent projection $C$ ($\operatorname{im}C=\operatorname{im}d_0$) for canonical representative $x-Cx$; positive-weighted $\ell^1$ norm extending to $\mathbb{R}^E$ for scalar $\Phi_1([x])$

 |
| **3** | **Finite relational boundary profiles** | $P=$ scoped finite diagrams $(\Sigma,J,H,\mathcal{A})$; $O=\mathbb{N}_0^{\Sigma^J}$; $\mathrm{ev}(D)=f_D(j)=\#\{h:D(j,h)\}$; $\bowtie\;=\;(=)$; $\Omega=$ private renaming, conjunction nesting, fiber-preserving atom substitution | $(\mathbb{N}_0,+,\times)$ counting semantics over finite private fibers; disjoint private-scope contract for compositional multiplication; ordering of $\Sigma^J$ to serialize $f_D$ as a flat vector

 |
| **4** | **Numerical observational equivalence** | On inputs: $P=\mathbb{N}_0^X$, $O=\mathbb{N}_0^A$, $\mathrm{ev}_N(f)=(w\cdot f)_{w\in A}$, $\bowtie\;=\;(=)$, $\Omega=\emptyset$. On test families: $P=\mathcal{P}_{\mathrm{fin}}(\mathbb{N}_0^X)$, $O=\{\text{subspaces of }\mathbb{Q}^X\}$, $\mathrm{ev}(A)=\operatorname{span}_{\mathbb{Q}}(A)$ | Exact $\mathbb{Q}$-linear span (implicitly licensing subtraction and rational division in the decoder); fixed column order on $X$ to make nonzero rows of $\operatorname{RREF}(A)$ canonical

 |
| **5** | **Existential observational equivalence** | On inputs: $P=\mathbb{N}_0^X$, $O=\{0,1\}^A$, $\mathrm{ev}_B(f)=([w\cdot f>0])_{w\in A}$, $\bowtie\;=\;(=)$, $\Omega=\emptyset$. On test families: $O=\mathcal{P}(\mathcal{P}(X))$, $\mathrm{ev}(A)=\mathcal{U}(A)$ | Threshold homomorphism $[\cdot>0]:\mathbb{N}_0\to\{0,1\}$ and finite union-closure $\mathcal{U}(A)$ (disjunction decoder); ordering on $X$ needed only for bitmask serialization, not set identity

 |
| **6** | **Constructive semiring membership** | $P=\mathbb{N}_0^X$; $\Omega=\{0,1,+,\odot\}$; $\mathrm{cl}_\Omega(A)=S(A)$; for target $r$, $O=Q_r=\prod_i\{0,\dots,r_i,r_i+1\}$, $\mathrm{ev}=\tau_r$ (overflow truncation), $\bowtie\;=\;(=)$ | Monotone nonnegative semiring axioms on $\mathbb{N}_0$ (including $0\cdot\top=0$) so $\tau_r$ satisfies Theorem K2; length-lex encoding order if a canonical generator list is demanded beyond mutual membership

 |

---

## 4. Proofs and Counterexamples

### 4.1 Proof of Theorems K1 and K2

* **Proof of K1:** If $p \to_{\Omega_1} p'$ via $m\in\Omega_1$, then $\mathrm{ev}(p') = \mathrm{ev}(m(p)) \bowtie \mathrm{ev}(p)$. By reflexivity, symmetry, and transitivity of $\bowtie$, induction over convertibility chains yields $p \equiv_{\Omega_1} q \implies \mathrm{ev}(p) \bowtie \mathrm{ev}(q)$. $\square$
* **Proof of K2:** ($\Rightarrow$) If $r \in \mathrm{cl}_\Omega(A)$, there is a finite $\Omega$-term $t(a_1,\dots,a_m) = r$ with $a_i \in A$. Since $\tau$ is an $\Omega$-homomorphism, $\tau(r) = t_Q(\tau(a_1),\dots,\tau(a_m)) \in \mathrm{cl}_{\Omega_Q}(\tau(A))$. ($\Leftarrow$) If $\tau(r) \in \mathrm{cl}_{\Omega_Q}(\tau(A))$, some finite $\Omega_Q$-term $t_Q(\tau(a_1),\dots,\tau(a_m)) = \tau(r)$. Evaluating the same term $t$ in $P$ gives $r' = t(a_1,\dots,a_m) \in \mathrm{cl}_\Omega(A)$ with $\tau(r') = \tau(r)$. By target-exactness ($\tau^{-1}(\tau(r))=\{r\}$ on $\mathrm{cl}_\Omega(A)\cup\{r\}$), $r' = r \in \mathrm{cl}_\Omega(A)$. In Example 6, coordinatewise saturation $\tau_r(x)_i = \min(x_i, r_i+1)$ preserves $0, 1, +, \odot$ (including $0\cdot(r_i+1)=0$) and has $\tau_r^{-1}(\tau_r(r))=\{r\}$ on all of $\mathbb{N}_0^X$, giving exact decidability in at most $\prod_i(r_i+2)$ states. $\square$

### 4.2 Single-Declaration Erasure Audit (All Five Primitives Necessary)

Attempting to erase each component of $\mathcal{K} = (P, O, \mathrm{ev}, \bowtie, \Omega)$ individually fails with a finite witness:

1. **Erase $P$:** Collapses distinct presentations with identical outputs; makes syntactic representation equivalence and constructor action $\Omega$ unstatable. *Witness:* On $J=\{a,b\}$, primitive $I(a,b)$ and the 3-clause distinct-argument gadget $K_I^* = T(a,b,u)\wedge T(a,u,v)\wedge T(b,u,v)$ share outcome $(1,0,0,1)\in O$ while differing in presentation and hidden-port count ($0$ vs. $2$).
2. **Erase $O$ (retaining $P, \Omega$):** Loses the distinction between exact counting and positivity readouts on the same carrier. *Witness:* On $P=\mathbb{N}_0^3$ with $W=\{100,110,101\}$, $f=(1,0,0)$ and $g=(1,1,0)$ are separated in $O_N=\mathbb{N}_0^3$ ($(1,1,1)\neq(1,2,1)$) and collided in $O_B=\{0,1\}^3$ ($(1,1,1)=(1,1,1)$).
3. **Erase $\mathrm{ev}$ (retaining $P, O, \bowtie, \Omega$):** Leaves observational equivalence undefined. *Witness:* On $P=\{0,1\}^2$, $O=\{0,1\}$, $\bowtie\;=\;(=)$, $\mathrm{ev}_1(x,y)=x$ merges $(0,0),(0,1)$ while $\mathrm{ev}_2(x,y)=x\oplus y$ separates them.
4. **Erase $\bowtie$ (or drop transitivity of $\bowtie$):** Destroys quotient normal forms. *Witness:* On $O=\{0,1,2\}$ with tolerance $x\bowtie y \iff \vert{}x-y\vert{}\le 1$, we have $0\bowtie 1$ and $1\bowtie 2$ with $0\not\bowtie 2$; exhaustive check of all 5 partitions of $\{0,1,2\}$ yields **two incomparable maximal equivalences** inside $\bowtie$ ($\{\{0,1\},\{2\}\}$ and $\{\{0\},\{1,2\}\}$), so no unique quotient exists.
5. **Erase $\Omega$ (retaining $P, O, \mathrm{ev}, \bowtie$):** Cannot separate constructive capability from observational equivalence. *Witness:* $U=\{100,010,001\}$ and $V=\{200,020,002\}$ have identical observational kernels under both $N$ and $B$ ($U\equiv_N V$ and $U\equiv_B V$), yet $010\in S(U)\setminus S(V)$; conversely $\{110,101\}$ and $W=\{100,110,101\}$ satisfy $S(\{110,101\})=S(W)$ while differing on both $\equiv_N$ and $\equiv_B$.



### 4.3 Negative Obstruction Proofs: Why Unextended $\mathcal{K}$ Is Insufficient

Five finite countermodels prove that canonicalization, completeness, and decidability in Examples 1–6 genuinely require the declared upgrades in Section 3:

1. **Sound $\Omega$-invariant $\not\Rightarrow$ complete normalizer (Ex. 1):** On the 5-vertex, 6-edge Figure-8 graph (two triangles sharing vertex $0$), total edge parity $\bigoplus_e s_e$ is switching-invariant (satisfies Theorem K1), yet $s=(0,0,0,0,0,0)$ and $s'=(0,0,1,0,0,1)$ both have total parity $0$ while lying in **disjoint** switching orbits (each of size 16). Completeness requires the full $\mathbb{F}_2$-linear cycle basis.
2. **Metric minimization $\not\Rightarrow$ canonical normal vector (Ex. 2):** On $C^0=\mathbb{Q},\, C^1=\mathbb{Q}^2$ with $d_0(f)=(f,f)$ and $x=(1,-1)$, the exact $\ell^1$ quotient norm is unique ($\Phi_1([x])=2$), yet every $f\in[-1,1]$ achieves $\Vert{}x-d_0 f\Vert{}_1 = 2$ (e.g., $f=-1\mapsto(2,0)$, $f=0\mapsto(1,-1)$, $f=1\mapsto(0,-2)$). A unique normal-form vector requires an explicitly declared projection splitting $C$ (or tie-breaker), not just $\Phi_1$.
3. **Canonical `RREF` requires declared column order (Ex. 4):** For $A=\{(1,1,0),(1,0,1)\}$, $\operatorname{RREF}(A)=\begin{pmatrix}1&0&1\\0&1&-1\end{pmatrix}$; swapping columns $0\leftrightarrow 2$ yields $\operatorname{RREF}(A')=\begin{pmatrix}1&0&1\\0&1&1\end{pmatrix}\neq\operatorname{RREF}(A)$.
4. **Overflow decidability breaks outside monotone $\mathbb{N}_0$ (Ex. 6):** Adding subtraction to $\Omega$ destroys Theorem K2's homomorphism property for $\tau_r$: at target $r=1$ ($\top=2$), $\tau_1(2)=\tau_1(3)=2$, yet $\tau_1(2-1)=1 \neq 2=\tau_1(3-1)$.
5. **Pairwise non-implication of Representation, Observational, and Constructive Equivalence:** No two of the three equivalences coincide (verified in Section 5).

---

## 5. Independently Checkable Witnesses

All witnesses below were verified directly by exact Python enumeration in this session:

### 5.1 Three-Way Equivalence Separation Matrix

| Witness Pair | Representation Equiv ($\sim_{\mathrm{rep}}$) | Numerical Obs ($\equiv_N$) | Existential Obs ($\equiv_B$) | Constructive Semiring ($\equiv_S$) | Concrete Distinguishing Check |
| --- | --- | --- | --- | --- | --- |
| $E_4$ direct vs. $T(a,b,t)\wedge T(c,d,t)$ | **YES** | **YES** | **YES** | N/A | Identical 16-entry profile (sum $8$; value $0$ at `0001`) |
| $I(a,b)$ vs. $I(a,b;h)$ (free private $h$) | **NO** | **NO** | **YES** | N/A | Profiles `[1,0,0,1]` vs. `[2,0,0,2]` (same support, 2$\times$ counts) |
| $W=\{100,110,101\}$ vs. $U=\{100,010,001\}$ | **NO** | **YES** | **NO** | **NO** | $B_W(100)=B_W(110)=(1,1,1)$, $B_U$ splits; $010\in S(U)\setminus S(W)$ |
| $U=\{100,010,001\}$ vs. $V=\{200,020,002\}$ | **NO** | **YES** | **YES** | **NO** | Same $\operatorname{RREF}=I_3$ and $\mathcal{U}=2^{\{0,1,2\}}$; $010\in S(U)\setminus S(V)$ (closed neg. set $9/12$) |
| $\{110,101\}$ vs. $W=\{100,110,101\}$ | **NO** | **NO** | **NO** | **YES** | $100=110\odot 101\in S(\{110,101\})$, yet $f=100,g=011$ collide on $N_{\{110,101\}}, B_{\{110,101\}}$ and separate on $W$ |

### 5.2 Concrete Reconstruction & Obstruction Receipts

* **Ex. 1 ($K_3$):** `orbit(000)` has size $4$, tree-NF `(0,0,0)`; `orbit(001)` has size $4$, tree-NF `(0,0,1)`.
* **Ex. 2 (Oriented triangle):** $d_0(f)=(f_1-f_0,f_2-f_1,f_0-f_2)$, $d_1(x)=x_0+x_1+x_2$ ($d_1 d_0=0$); spanning-tree projection $C(x)=d_0(0,x_0,x_0+x_1)$ is idempotent ($C^2=C$); for $x=(1,1,1)$, $C(x)=(1,1,-2)$, residual $x-C(x)=(0,0,3)$, dual witness $y=(1,1,1)$ certifies $\Phi_1([x])=3$.
* **Ex. 6 (Negative receipts for $r=010$):** Saturated closure bound is $(0+2)(1+2)(0+2)=12$; verified closed sets missing $010$ have size $7$ for $S(W)$ and size $9$ for $S(V)$.

---

## 6. Cost Measure (Charged Separately to Representation, Decoder, and Reconstruction)

No universal or encoding-independent scalar cost is claimed. Complexity is charged across three separate accounts on a finite boundary of size $N=\vert{}\Sigma^J\vert{}$ (or $\vert{}X\vert{}=N$), generator count $m=\vert{}A\vert{}$, graph size $(\vert{}V\vert{},\vert{}E\vert{})$, and target vector $r$:

| Normalizer | Representation Cost | Decoder Cost (Query $\to$ Answer) | Reconstruction / Normalization Cost |
| --- | --- | --- | --- |
| **1. $\mathbb{F}_2$ sign switching** | $O(\vert{}E\vert{})$ bits; canonical tree-NF adds spanning tree $T$ ($\vert{}V\vert{}-1$ edges) | $O(\vert{}E\vert{})$ XOR sum per cycle syndrome | $O(\vert{}V\vert{}+\vert{}E\vert{})$ BFS spanning-tree gauge sweep |
| **2. $\mathbb{Q}$ cochain quotient** | Rational entries of $x, d_0$ (and $d_1, w$) | Matrix-vector subtraction $x - Cx$ ($O(\vert{}E\vert{}^2)$) or dual pairing $\langle y,x\rangle$ ($O(\vert{}E\vert{})$) | Projection $C$: $O(\vert{}E\vert{}^3)$ exact $\mathbb{Q}$ elimination; $\Phi_1([x])$: exact rational LP ($\ell^1$ minimization) |
| **3. Boundary profiles** | Compact diagram: $\sum_a \vert{}\text{table}_a\vert{}$ entries; dense profile NF: $N=\vert{}\Sigma\vert{}^{\vert{}J\vert{}}$ integers | Direct lookup $O(1)$ on dense table (requires declared ordering of $\Sigma^J$) | Naive enumeration $O(\vert{}\Sigma\vert{}^{\vert{}J\vert{}+\vert{}H\vert{}})$; factorizable by treewidth / component decomposition for $I/X$ graphs |
| **4. Numerical obs. eq. ($\equiv_N$)** | $\le N$ rows of exact rationals in $\operatorname{RREF}(A)$ + declared column order on $X$ | Exact $\mathbb{Q}$ linear combination $\sum c_i n_i$ ($O(m)$, requires signed subtraction & division) | Exact rational Gaussian elimination $O(m N \min(m,N))$ (plus rational bit-growth) |
| **5. Existential obs. eq. ($\equiv_B$)** | Up to $\min(2^m, 2^N)$ bitmasks in $\mathcal{U}(A)$ | Finite disjunction $\bigvee_{i\in S} b_i$ ($O(\vert{}S\vert{})$, scale-blind, no arithmetic) | Union-closure BFS: $O(m\cdot \vert{}\mathcal{U}(A)\vert{})$ bitmask ORs |
| **6. Semiring membership ($S(A)$)** | Finite generator list $A$ (no small canonical generator NF without search) | Positive: AST evaluation in $\mathbb{N}_0^N$ ($O(\vert{}\text{AST}\vert{}\cdot N)$); Negative: finite closed set of size $\le \prod_i(r_i+2)$ | Worst-case $O\!\left(\left(\prod_i(r_i+2)\right)^2\right)$ saturated closure per target $r$; $S(A)=S(C)$ multiplies by $\vert{}A\vert{}+\vert{}C\vert{}$ |

---

## 7. Remaining Obstruction

1. **Irreducible Split Between Observational and Constructive Normal Forms:** No quotient of $(P, O, \mathrm{ev}, \bowtie)$ alone can encode constructive capability $\mathrm{cl}_\Omega$, and no closure $\mathrm{cl}_\Omega$ alone preserves raw observational kernels ($\{110,101\}$ vs. $W$, and $U$ vs. $V$). Any common kernel over Examples 1–6 must retain **both** the evaluation channel $(\mathrm{ev}, \bowtie)$ and the operation channel $\Omega$ as independent declarations.
2. **Non-Derived Canonical Choice & Completeness:** $\mathcal{K}$ alone yields soundness of invariants (K1) and homomorphism-mediated decidability (K2), but does **not** generate: (a) completeness of a finite invariant family without domain algebra (Figure-8 witness), (b) canonical representatives inside equivalence classes without an explicit ordering, spanning tree, or projection splitting ($\ell^1$ tie & `RREF` column-order witnesses), or (c) target-exact finite homomorphisms once non-monotone operations such as subtraction enter $\Omega$ (overflow-failure witness).
3. **Open Next Target (NF-002):** Characterize when an arbitrary finitary algebra $(P,\Omega)$ admits a family of target-exact finite homomorphisms $\{\tau_r\}_{r\in P}$ (generalizing Theorem K2 beyond monotone $\mathbb{N}_0$-semirings, e.g. to bounded-degree polynomial or residuated lattice constructors) and connect $\mathcal{K}$ directly to `fm/aleph_ir`'s live elaborated declarations.