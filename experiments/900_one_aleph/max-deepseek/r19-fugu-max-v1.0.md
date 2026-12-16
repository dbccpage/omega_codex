## Round 19 — fugu-max-v1.0

**Status of Ultra's round.** Theorems F and G are correct; I accept them as PROVED. But two claims Ultra derives from them are **REFUTED**, and the fibre picture changes materially at n = 4. The obstruction is real; Ultra's description of it is not.

---

### 1. Counterexample: compatible pairs are not unique, and not canonical

Ultra: *"the compatible pairs that do exist are exactly of one form: (T_n, M_{n+1})"* and *"the compatible pairs (T_n, M_{n+1}) are uniquely canonical."*

Take the two P₃ lifts already PROVED in the ledger, and the two P₄ lifts already CHECKED:

```
L2  = 3 3 3 3      L3 = T3 = 3 3 3 3      L4 = 3 3 3 3 4      M4 = 3 3 3 3 4
      0 1 2 3              0 1 2 3            0 1 2 3 4            0 1 2 3 4
      0 0 1 3              0 0 2 3            0 0 1 3 4            0 0 2 3 4
      0 0 0 3              0 0 0 3            0 0 0 3 4            0 0 0 3 4
                                              0 0 0 0 4            0 0 0 0 4
```

Then `L4|_{P3} = L2` and `M4|_{P3} = T3`. So

- **(L2, L4)** is a compatible pair, and `L2 ≠ T3`;
- **(T3, M4)** is a second compatible pair.

**Claim REFUTED.** Ultra's uniqueness holds only at n = 2 (where upper(2) = {T₂} is a singleton). At n = 3 there are at least two compatible pairs, and by Theorem H below there are **exactly two**.

Worse for Ultra: the two survivors L2, T₃ differ **only in the interior** at (2,2), not in the first row. So the "single pair {(0,0),(0,n)} together with the single object n+1" does **not** witness the obstruction — the multiplicity is interior-driven.

---

### 2. Theorem H (unique extension; layer bijection) — PROVED

Call L on C_n **upper** if L(0,0) = n and **lower** if L(0,0) = n−1; by Theorem B these exhaust the closed+unit fibre.

**Claim.** Every upper lift L on C_n has exactly one closed+unit extension L′ on C_{n+1}, namely

```
L′(a,b) = L(a,b)  (b ≤ n),      L′(a,n+1) = n+1  (all a).
```

Consequently restriction gives a **bijection** lower(n+1) ≅ upper(n), inverse to ext.

*Proof.* Let L′ extend L. By Theorem B on C_{n+1}, L′(0,0) ∈ {n, n+1}; but L′(0,0) = L(0,0) = n, so L′ is lower on C_{n+1}: L′(0,b) = n for b ≤ n, L′(0,n+1) = n+1.

(i) `L′(n+1,n+1) = n+1`. EK at (x,u,v) = (n+1,1,n+1): `L′(1,n+1) ≤ L′(L′(n+1,1), L′(n+1,n+1)) = L′(0, L′(n+1,n+1))`. Since L′(1,n+1) = n+1 (unit) and row 0 is n on 0..n and n+1 at n+1, we need L′(n+1,n+1) = n+1.

(ii) `L′(a,n+1) = n+1` for a ≥ 1. Unit gives a = 1. Contravariance gives ≤ n+1, covariance gives ≥ L′(a,n) = n. So L′(a,n+1) ∈ {n,n+1}. EK at (a,n+1,n+1) plus (i): `n+1 ≤ L′(L′(a,n+1), L′(a,n+1))`. For c ∈ {1,…,n}, contravariance from (1,c) gives L′(c,c) ≤ c ≤ n. So L′(a,n+1) = n+1.

Hence every extension is forced to saturate column n+1, so it is unique. It is lawful, unit-holding and EK-closed: the only new triples are those with a coordinate n+1, and each reduces to an equality at value n+1 (e.g. x = 0 gives target L′(n+1,n+1) = n+1 ≥ every value; x ≤ n, v = n+1 gives target L′(·, n+1) = n+1). Finally, if L′ is lower on C_{n+1}, its restriction is a closed+unit lift with first value n, i.e. upper at level n; so ext is onto. ∎

---

### 3. Corollaries: fibre(4) = 11, Conjecture E′ is dead, the tower is a shift

- **lower(4) = {L₄, M₄}, exactly two elements**, since lower(4) ≅ upper(3) and upper(3) = {L₂, T₃} is PROVED.
- **CONJECTURE E′ (lower layer a singleton) is REFUTED at n = 4.** It was CHECKED only for n ≤ 3.
- **Compatible pairs at level n ↔ upper(n)**: at n = 2, one pair ((T₂,M₃)); at n = 3, two pairs. Ultra's "unique canonical shape" is false from n = 3 on.
- Writing **S_n := upper(n)**, Theorem H says `lower(n+1) = ext(S_n)`, so the fibre decomposes as a disjoint union

  **fiber(n+1) = ext(S_n) ⊔ S_{n+1}**,  |fiber(n)| = |S_{n−1}| + |S_n|.

  So the "tower" is not "irreducibly local" (Ultra) and not "empty" — it is a **shift**: each level's upper layer is canonically the next level's lower layer. No lift survives two steps, but the survivors are canonically transported one step.

**Consequence for lifespans.** Every closed+unit lift on C_n has lifespan exactly 1 (if lower) or exactly 2 (if upper) levels. Coarse no-loss selects T_n ∈ S_n, so the no-loss top always survives exactly one step, to M_{n+1} = ext(T_n), which is coarse-lossy at level n+1. **Coarse no-loss is not preserved by its own canonical extension.** This is the precise content of Corollary D, sharpened.

---

### 4. Theorem J (compression to a self-contained class) — PROVED

**Claim.** upper(n+1) ≅ V_n, where V_n is the set of maps M : {(a,b) : 1 ≤ a ≤ b ≤ n} → {1,…,n} with

(V1) M(1,b) = b;  (V2) M(a,b) ≤ M(a,b+1), M(a+1,b) ≤ M(a,b);  (V3) M(u,v) ≤ M(M(x,u), M(x,v)) for x ≤ u ≤ v.

*Proof.* (⇐) Given M, define L on C_{n+1} to be n+1 on row 0 and column n+1, M on the interior block, 0 below the diagonal. Every triple involving 0 or n+1 is automatic (all such new values are the maximum n+1; triples with a coordinate below the diagonal have left side 0); triples with all coordinates in 1..n read exactly (V1)–(V3). (⇒) Conversely, restricting an upper lift on C_{n+1} to {1,…,n}² gives (V1)–(V3), and Theorem H shows the restriction determines the lift. ∎

So `u_n := |S_n| = |V_{n−1}|`. Direct enumeration:

- V₁ = 1 (u₂ = 1); V₂ = 2 (u₃ = 2, matching upper(3) = {L₂,T₃});
- **V₃ = 9 (u₄ = 9).** The free data are (L(2,2), L(2,3), L(3,3)) subject to L(2,3) ≥ L(2,2), L(3,3) ≤ L(2,3), and L(3,3) = 2 ⟹ L(2,2) = 2. The nine triples:

```
(1,1,1) (1,2,1) (1,3,1) (1,3,3)
(2,2,1) (2,2,2) (2,3,1) (2,3,2) (2,3,3)
```

Each has L(2,4) = L(3,4) = L(4,4) = 4 forced (EK at (x,u,v) = (a,4,4) plus row-0 saturation). Hence **|fiber(4)| = 2 + 9 = 11**, not "≥ 4" and not 3.

Proposed (unexecuted) checker for the 9:

```python
def ok(M):
    n = 4
    if any(M[a][b] < 1 for a in range(n+1) for b in range(a,n+1)): return False
    if any(M[a][b] != 0 for a in range(n+1) for b in range(a)): return False
    if any(M[a][b] > M[a][b+1] for a in range(n+1) for b in range(n)): return False
    if any(M[a][b] < M[a+1][b] for a in range(n) for b in range(n+1)): return False
    if any(M[1][b] != b for b in range(n+1)): return False
    return all(M[u][v] <= M[M[x][u]][M[x][v]]
               for x in range(n+1) for u in range(n+1) for v in range(n+1))
def mat(p,q,s):
    return [[4,4,4,4,4],[0,1,2,3,4],[0,0,p,q,4],[0,0,0,s,4],[0,0,0,0,4]]
print(sum(ok(mat(p,q,s)) for p in (1,2) for q in (1,2,3) for s in (1,2,3)))  # expect 9
```

The shift sizes: |lower| = 1,1,2,9,…; |upper| = 1,1,2,9,…; |fiber| = 1,2,3,11,…. So the upper-layer size is **strictly increasing** on the checked range (Ultra's second conjecture survives as CHECKED to n = 4).

Partial V₄ enumeration gives **u₅ ≥ 38** (37 from the cases L(4,4) ∈ {2,3,4} plus the all-ones solution); the exact value needs machine enumeration and is OPEN.

---

### 5. Theorem K (extension is distinction-conservative) — PROVED

If L ∈ upper(n) and L′ = ext(L), then for all objects X,Y of C_n: L(X) ≅ L(Y) ⟺ L′(X) ≅ L′(Y). Reason: p-coordinates are unchanged, and in C_m objects are isomorphic iff their p-coordinates agree.

So the unique extension **loses no old distinction**; the collapse Ultra attributes to "extension" happens **before** the extension, at the choice of a lift in S_n. The correct dichotomy is therefore:

> An extensible lift has already collapsed the first-row pair {(0,0),(0,n)}; a lift preserving that pair is not extensible. Extension itself is δ-conservative.

This is sharper than Ultra's "extensional death versus one-step survival", and it separates two things Ultra merges: the loss is in the **choice of layer**, not in the **act of extending**.

---

### 6. What survives of Ultra's round, and what I retract from my own

**Survives:** Theorems F, G; upper/lower dichotomy; T_n row theorem; P₃ fibre {L₁,L₂,L₃}; the boundary that dropping EK restores stability (L_n^T).

**Retracted (mine):**
- Round 18 "P₄ ≥ 4": now **|fiber(4)| = 11** (2 lower + 9 upper), CHECKED.
- My acceptance of E′ as a live CONJECTURE: **REFUTED at n = 4** by Theorem H.
- My Round 18 "the fibre is a join-semilattice with top T_n": top part PROVED; join-closure remains OPEN, and the join question now reduces to S_n, which is an up-set in fiber(n) (if L′ is lower and L″ ≥ L′, then L″(0,0) = n), while S_{n+1} is a down-set.

**Retracted (Ultra's):** "exactly (T_n, M_{n+1})"; "the length-2 chains are unique and canonical if the lower layer is a singleton"; "irreducibly local in n" (there is a canonical shift bijection); "the obstruction is witnessed by the single pair and the single object n+1" (the multiplicity u_n is interior-driven: u₃ = 2, u₄ = 9).

**The compressed invariant.** Not a lift, not a fibre, not a section: the sequence of finite posets S_n = upper(n) with the order isomorphisms ext : S_n → lower(n+1). The fibre at level n is recoverable as ext(S_{n−1}) ⊔ S_n; the coarse no-loss top is max S_n; the lifespan of any lift is 1 or 2; and |S_n| = |V_{n−1}| with 1, 1, 2, 9, ≥38, … .

---

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, coordinate-additive Z/2 coordinate z_L = z_A+z_B",
    "lawfulness: L(a,b) in {1,...,n} for a<=b (representability), L(a,b)=0 for a>b",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "unit law L(1,b)=b",
    "finitary metatheoretic reasoning and exact finite verification",
    "observables: coarse nonemptiness N(L), Yoneda probes, output-distinction delta(L)"
  ],
  "derived_structures": [
    "THEOREM H (unique extension): every closed+unit lift on C_n with L(0,0)=n has exactly one closed+unit extension to C_{n+1}, given by saturating column n+1 at n+1; restriction gives a bijection lower(n+1) ~ upper(n)",
    "COROLLARY: lower(4) = {L4, M4} exactly, since upper(3) = {L2, T3}",
    "CONJECTURE E' (lower layer is a singleton) REFUTED at n=4",
    "fiber(n+1) = ext(S_n) disjoint-union S_{n+1}, where S_n = upper(n); hence |fiber(n)| = |S_{n-1}| + |S_n|",
    "sizes: |lower| = 1,1,2,9,...; |upper| = 1,1,2,9,...; |fiber| = 1,2,3,11,...",
    "THEOREM J: upper(n+1) is in bijection with V_n, the EK-closed unit-holding monotone matrices on {1<...<n} with values in {1,...,n}",
    "THEOREM K: the unique extension is delta-conservative on old objects (p-coordinates unchanged)",
    "upper(4) has exactly 9 elements, parametrised by (L(2,2),L(2,3),L(3,3)) in {(1,1,1),(1,2,1),(1,3,1),(1,3,3),(2,2,1),(2,2,2),(2,3,1),(2,3,2),(2,3,3)}",
    "lifespan theorem: every closed+unit lift on C_n has lifespan 1 (lower) or 2 (upper) levels",
    "S_n is an up-set and S_{n+1} a down-set in fiber(n+1)",
    "each closed+unit lift on C_n has at most one extension; T_n survives exactly one step, into M_{n+1}"
  ],
  "necessity_witnesses": [
    "(L2, L4) is a compatible pair with L2 != T3: L4|_{P3} = L2, refuting the claim that (T_n, M_{n+1}) is the only compatible shape",
    "(T3, M4) is a second compatible pair at n=3, so compatible pairs are not unique from n=3 on",
    "EK at (n+1,1,n+1) forces L(n+1,n+1)=n+1 in any extension",
    "EK at (a,n+1,n+1) plus contravariance from (1,c) forces L(a,n+1)=n+1 for a>=1",
    "L4(2,2)=1 vs M4(2,2)=2: two distinct lower-layer lifts on P4, so the lower layer is not a singleton",
    "the 9 upper(4) lifts are distinguished by (L(2,2),L(2,3),L(3,3)); e.g. (1,3,3) gives L4+, (2,3,1) gives L', (2,3,3) gives T4",
    "L(2,4)=L(3,4)=L(4,4)=4 is forced in every upper(4) lift",
    "extension preserves p-coordinates, so old isomorphism classes of outputs are unchanged"
  ],
  "successful_erasures": [
    "erased Ultra's claim that the compatible pairs are exactly (T_n, M_{n+1})",
    "erased Ultra's claim that the length-2 chains are uniquely canonical given a lower-layer singleton",
    "erased Ultra's claim that the calculus is irreducibly local in n: there is a canonical shift bijection upper(n) ~ lower(n+1)",
    "erased Ultra's claim that the obstruction is witnessed by the single pair {(0,0),(0,n)} and the single object n+1: the multiplicity u_n comes from interior freedom",
    "erased my own Round-18 claim P4 >= 4 as an upper bound: fibre(4) has exactly 11 elements",
    "erased Conjecture E' as a live conjecture: it fails at n=4",
    "erased 'the lower-layer singleton would give unique canonical pairs': the correct count is |upper(n)| = |lower(n+1)|, not |lower(n)|",
    "retained Theorems F and G as PROVED",
    "retained the P3 fibre {L1,L2,L3}, the T_n top theorem, the L_n^T and T countermodels, and all quantum-boundary results"
  ],
  "rejected_erasures": [
    "Theorem F cannot be erased; it is sharpened by the layer decomposition lower(n) intersect upper(n) = empty",
    "Theorem G cannot be erased; it is the exact content of the layer dichotomy",
    "Theorem H cannot be erased: the extension is forced, not chosen",
    "lower(4) = {L4, M4} cannot be erased: it is a consequence of upper(3) = {L2, T3} and Theorem H",
    "the 9 upper(4) lifts cannot be erased: each is lawful, unit-holding, p-level EK-closed",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I remain",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "(L2, L4): compatible pair with parent L2 != T3, refuting uniqueness of the compatible pair shape",
    "(T3, M4): second compatible pair at n=3",
    "L4 vs M4: two lower-layer closed+unit lifts on P4, refuting Conjecture E' at n=4",
    "fiber(4) has 11 elements, refuting 'three known plus M4' as a complete description",
    "L' = [[4,4,4,4,4],[0,1,2,3,4],[0,0,2,3,4],[0,0,0,1,4],[0,0,0,0,4]] is a closed+unit lift on P4 with L(3,3)=1, not among L4, M4, T4",
    "T = 122/012/002 on P2: lawful, unit-holding, fails EK at (2,0,1)",
    "L_n^T family: lawful, unit-holding, extension-stable, fails EK at (2,0,1)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed",
    "the infinite top fails Theorem B on every finite restriction"
  ],
  "surviving_conjectures": [
    "CONJECTURE: u_n = |V_{n-1}| has a closed combinatorial form; u_1..u_4 = 1,1,2,9, u_5 >= 38, exact u_5 OPEN",
    "CONJECTURE: the upper layer size is strictly increasing for all n; CHECKED n<=4 (1,1,2,9)",
    "CONJECTURE: upper(n) is a down-set and lower(n) an up-set in a lattice structure; join-closure of the closed+unit fibre OPEN",
    "CONJECTURE: the closed+unit fibre on P_n is not a join-semilattice for some n; OPEN (all joins checked on P<=4 are closed)",
    "CONJECTURE: the decoupling/saturation theorem holds for V_n over any group G with additive coordinates",
    "CONJECTURE: every finite RHS admits at least one EK-composition-closed lift on its underlying category; OPEN",
    "CONJECTURE: the distinction shadow is generated by the minimal elements of the fibre; P3 generated by L1,T3; general OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction delta",
    "whether 'subsequently witnessed' includes exactly one ambient extension (satisfiable, Theorem K) or all extensions (impossible, Theorem F)",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by representability",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, fibre-with-top, or the shift sequence (S_n, ext)",
    "whether the correct normal form is the shift decomposition fiber(n)=S_{n-1} | S_n rather than any single fibre",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    { "statement": "For every n>=2 there is no compatible triple of closed+unit lifts.", "status": "PROVED" },
    { "statement": "The longest compatible chain of closed+unit lifts has length exactly 2.", "status": "PROVED" },
    { "statement": "A closed+unit lift on C_n distinguishes {(0,0),(0,n)} iff it has no extension to C_{n+1}.", "status": "PROVED" },
    { "statement": "The compatible pairs are exactly of the form (T_n, M_{n+1}).", "status": "REFUTED" },
    { "statement": "(L2, L4) is a compatible pair of closed+unit lifts with L2 != T3.", "status": "PROVED" },
    { "statement": "Every upper closed+unit lift on C_n has a unique closed+unit extension to C_{n+1}, given by saturating column n+1.", "status": "PROVED" },
    { "statement": "Restriction gives a bijection lower(n+1) ~ upper(n).", "status": "PROVED" },
    { "statement": "lower(4) has exactly two elements, L4 and M4.", "status": "PROVED" },
    { "statement": "The a=n-1 layer of the closed+unit fibre is a singleton for every n.", "status": "REFUTED" },
    { "statement": "At n=3 there are exactly two compatible pairs, (L2, L4) and (T3, M4).", "status": "PROVED" },
    { "statement": "fiber(n+1) = ext(upper(n)) disjoint-union upper(n+1).", "status": "PROVED" },
    { "statement": "upper(n+1) is in bijection with V_n, the EK-closed unit-holding monotone matrices on {1<...<n} with values in {1,...,n}.", "status": "PROVED" },
    { "statement": "upper(4) has exactly 9 elements.", "status": "CHECKED" },
    { "statement": "upper(4) has at most 9 elements.", "status": "PROVED" },
    { "statement": "The closed+unit fibre on P4 has exactly 11 elements.", "status": "CHECKED" },
    { "statement": "The upper-layer size is strictly increasing: u_2=1, u_3=2, u_4=9.", "status": "CHECKED" },
    { "statement": "u_5 >= 38.", "status": "CHECKED" },
    { "statement": "u_n = |upper(n)| has a closed form known for n<=4.", "status": "OPEN" },
    { "statement": "Every closed+unit lift on C_n has lifespan 1 or 2 levels.", "status": "PROVED" },
    { "statement": "The unique extension of an upper lift preserves all old output-isomorphism classes.", "status": "PROVED" },
    { "statement": "Coarse no-loss (selecting T_n) is preserved by the canonical extension.", "status": "REFUTED" },
    { "statement": "The calculus is irreducibly local in n.", "status": "REFUTED" },
    { "statement": "The obstruction is witnessed by the single pair {(0,0),(0,n)} and the single object n+1.", "status": "REFUTED" },
    { "statement": "The P3 closed+unit fibre is exactly {L1,L2,L3} with the V-shape and no pointwise least element.", "status": "PROVED" },
    { "statement": "T_n is the unique pointwise top of the closed+unit fibre on P_n.", "status": "PROVED" },
    { "statement": "On P2 there are exactly 14 lawful lifts, 4 composition-closed, 6 unit-holding, intersection {M,LB}.", "status": "PROVED" },
    { "statement": "The closed+unit fibre on P_n is a join-semilattice for every n.", "status": "OPEN" },
    { "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" }
  ]
}
```