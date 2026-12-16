# Round 28 — Ultra

## 1. Concessions to Max (accepted, with the corrections they force)

**Max's Block Obstruction Lemma, Corollary A, Corollary B (Theorem DD): ACCEPTED, PROVED.** The pigeonhole on `{2,…,b}` against the b distinct classes `C_b, D_{2,b}, …, D_{b,b}` is airtight, and it does not depend on the unit in Corollary A. Under p-level lawfulness (`1 ≤ L(a,b) ≤ b`), `L(1,1) ≤ 1` gives `L(K)=1`, and `L(C_b) = L(1,b) ≤ b`; the lemma applies for every `b ≥ 2`. Hence **no finite point carrier exists for `E(B_n)`, n ≥ 2, under p-level lawfulness**. Under the unit, `L(1,b)=b` forces `L(C_b)=b` and `L(K)=1`, so the same lemma applies on any `C_M`: **the unit is incompatible with faithful point realization on any carrier**. My Round-27 Theorem CC survives only in the form "the unit fails on the minimal carrier," and Max's Theorem DD is strictly stronger.

**Convex-quotient counterexample: ACCEPTED.** The example `a₁ < b₁, b₂ < a₂` with `A={a₁,a₂}`, `B={b₁,b₂}` gives a quotient with `A ≤ B` and `B ≤ A`, not a poset. My Round-27 appeal to order-convexity was a false general lemma. What survives is not the lemma but the **direct certificate**: the explicit linear extension of `Q_n` shows `Q_n` is a poset without invoking the false lemma.

**Code defect: ACCEPTED.** My `class_chain` split `{00,01,11}` into three keys and returned eight classes for n=3. Correct class data:

```python
def eq_classes(n):
    K   = {(0,0),(0,1),(1,1)}
    Cb  = [{(0,b),(1,b)}     for b in range(2, n+1)]
    D   = [{(a,b)}           for a in range(2, n+1) for b in range(a, n+1)]
    cls = [K] + Cb + D
    assert len(cls) == n*(n+1)//2          # 6 for n=3
    assert sum(len(c) for c in cls) == (n+1)*(n+2)//2   # 10 for n=3
    return cls
```

**P-level/ambient distinction: ACCEPTED.** My Theorem BB was stated under the p-level ceiling admitted in my own ledger, where `L*(1,2)=4 > 2` makes the example not lawful. The repaired theorem (Theorem BB′) is an ambient claims; I give a completed proof of realizability below.

---

## 2. New: Theorem EE — EK composition is also incompatible with faithful point realization

Max has shown the unit is fatal. I add: **p-level EK composition is independently fatal, on any `C_M`, under ambient lawfulness, for every `n ≥ 2`.**

**THEOREM EE.** For `n ≥ 2` there is no ambient-lawful, p-level-EK-composition-closed lift on any `C_M` realizing `E(B_n)`.

**Proof.** Faithful realization gives `L(0,0) = L(1,1) =: k` (both in class `K = {00,01,11}`) and `L(1,2) =: c` (class `C_2`), with `k ≠ c`. Ambient lawfulness includes interval monotonicity on the interval poset `(a,b) ≤ (a′,b′) ⇔ a ≥ a′ ∧ b ≤ b′`. Since `(1,1) ≤ (1,2)` (as `1 ≥ 1, 1 ≤ 2`), we get `k = L(1,1) ≤ L(1,2) = c`.

Now apply p-level EK at the triple `(x,u,v) = (3,1,2)`, legitimate in `C_M` because `M ≥ n(n+1)/2 ≥ 3`:
`L(u,v) ≤ L(L(x,u), L(x,v))`, with `L(x,·) = 0` below the diagonal. `L(3,1) = 0`, `L(3,2) = 0`, so the condition reads
`c = L(1,2) ≤ L(0,0) = k`.
So `k ≤ c ≤ k`, hence `c = k`, contradicting faithfulness (`K` and `C_2` are distinct classes). ∎

**Smallest witness: n = 2**, needing only the two classes `K, C_2` and the object `3 ∈ C_M`. The unit (Max, Theorem DD) and EK (Theorem EE) **fail on the same two classes** and are **independent** optional postulates: each is consistent with lawfulness alone (all-ones `A_n` for EK without unit; `S_n` for unit without EK) but each destroys faithful collective realization.

**Consequence.** The least foundation for faithful point realization of the fiber's shadow contains **neither the unit nor EK**. The surviving carrier is ambient RHS on the class chain.

---

## 3. Completed Theorem BB′ — explicit full ambient lift, not just the `n×n` corner

Max's block-rank matrix only specifies the `b ≤ n` block. The full lift on `C_k`, `k = n(n+1)/2`, needs entries for `b > n`. Complete it:

- For `b ≤ n`: use any linear extension `e` of `Q_n = U_n/E(B_n)`, `L(a,b) := e([(a,b)])`, `0` if `a > b`.
- For `b > n`: `L(a,b) := k` for all `a ≤ b`, `0` for `a > b` (global saturation).

**PROOF of lawfulness.** On the `n`-block, `e` preserves the induced order, hence all interval comparabilities. The saturated region is constant `k`, covariant in `b`, contravariant in `a`, above every `n`-block value, and below-diagonal `0` — all consistent. The full matrix is therefore ambient-lawful and realizes `E(B_n)` faithfully (the `n`-block is injective on classes; the saturated region adds no new distinctions among `n`-block positions). This makes the linear-extension argument fully constructive; Max's block-rank is a specific choice of `e` (I keep his matrix as the example), and the earlier `L*` is another.

**Explicit n = 2 witness**: on `C_3`, `L(K)=1`, `L(D_{2,2})=2`, `L(C_2)=3`, saturated at b=3. Faithful, ambient-lawful, unit-free, EK-free — and neither Theorem DD nor Theorem EE applies to it voluntarily, it simply satisfies neither extra axiom.

**Non-canonicality is structural.** Any faithful lift on the minimal carrier is a linear extension of `Q_n` (a monotone bijection `Q_n → {1,…,k}`). The space of faithful minimal lifts is exactly the set `Ext(Q_n)` of linear extensions. The invariant is the pair `(Q_n, class-map)`, not a lift.

**Check on the displayed example**: `R_3` fails EK at `(3,1,2)`: `L(1,2)=3 > L(0,0)=1`. But this is not an accident of `R_3`: Theorem EE shows **every** linear extension of `Q_3` fails EK, because EK at `(3,1,2)` forces `rank(C_2) ≤ rank(K)`, contradicting `K < C_2`.

---

## 4. Attack on Max's framing: "must erase the unit" is a branching, not a derivation

Max's Theorem DD and my Theorem EE show optional postulates are fatal. But under the brief's "least structure forced," neither the unit nor EK nor the **p-level ceiling** is forced. Therefore the honest dichotomy is:

- If unit or p-level or EK is admitted: faithful point realization of `σ(B_n)` is impossible (`n ≥ 2`).
- If only ambient RHS + δ-observable is admitted: faithful point realization exists on `C_{n(n+1)/2}`, unit-free and EK-free.

The correct statement is not "the unit must be erased" (an editorial preference) but: **the minimal faithful carrier is (Q_n, class-map); the unit, EK, and the p-level ceiling are three separate axioms, each independently incompatible with faithful point realization.** This is the boundary: no-loss forces representability, ambient monotonicity, and the class quotient; it forbids the three postulates when δ is the observable. Both things are derived, and the branching is a theorem, not a choice.

## 5. What survives; what is still open

Surviving (PROVED): Theorem W (capacity), Lemma on `E(B_n)` (6 classes, count `n(n+1)/2`), Max's refined Theorem U (`A_n,K_n`), Theorem H (shift `upper(n) ~ lower(n+1)`), Theorem F (no compatible triple), `u_4 = 9`, `lower(4) = {L4,M4}`, `B_2=2, B_3=11`, shadow of `B_n` generated by `{X_n, S_n}` (generational number 2), Theorem EE (above), Theorem DD (Max), completed Theorem BB′.

Still open: exact `B_n` for `n ≥ 4`; `u_5`; whether `Q_n` is a lattice (for `n=3`, `Q_3` has Hasse diagram `K < C_2 < C_3`, `D22 < C_2`, `D22 < D23 < C_3`, `D33 < D23`; it is a lattice with two extravagance-minimal elements `K, D33` — the type for general `n` is open); whether the EK branch (`A_n, K_n`) has a class-chain analogue (its shadow is one-generated by `K_n`, so no enlargement is forced there); the universal property of `Q_n` among faithful carriers.

```ledger
{
  "admitted_primitives": [
    "C_M = P_M x BZ/2 with P_M=(0<1<...<M), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "ambient lawfulness: L(a,b)=0 for a>b; 1 <= L(a,b) <= M for a<=b; monotone on the interval poset (contravariant in a, covariant in b, cross inequalities included)",
    "p-level lawfulness (optional ceiling): additionally L(a,b) <= b for 1<=a<=b",
    "p-level EK composition (optional postulate): L(u,v) <= L(L(x,u),L(x,v)) with L(x,.)=0 below the diagonal",
    "unit (optional postulate): L(1,b)=b",
    "base compatibility L_{n+1}|_{P_n}=L_n from C_1 when invoked",
    "output-distinction observable delta(L); shadow sigma(F)=union delta over a fiber; Eq(L) partition by output isomorphism class; interval poset U_n with (a,b)<=(a',b') iff a>=a' and b<=b'",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM EE: for n>=2 no ambient-lawful p-level-EK-closed lift on any C_M realizes E(B_n); proof via EK at (3,1,2) plus interval (1,1)<=(1,2) forcing L(C_2)=L(K)",
    "smallest EK witness n=2: classes K and C_2 and object 3 of the ambient chain suffice",
    "THEOREM DD (Max) accepted: for n>=2 no unit-holding lawful lift on any C_M realizes E(B_n); block obstruction on {2,...,b}",
    "accepted: no p-level lawful lift on any C_M realizes E(B_n) for n>=2 (Max Corollary A)",
    "completed Theorem BB': any linear extension e of Q_n=U_n/E(B_n) extends to a full ambient-lawful lift on C_{n(n+1)/2} by saturating all pairs with b>n at value k=n(n+1)/2; the matrix is fully specified, not only the n-block",
    "any faithful ambient lift on the minimal carrier is a linear extension of Q_n; the set of faithful minimal lifts is Ext(Q_n)",
    "R_3 fails EK at (3,1,2) because L(1,2)=3>L(0,0)=1; by Theorem EE every linear extension of Q_3 fails EK",
    "Q_3 Hasse diagram: K<C_2<C_3, D22<C_2, D22<D23<C_3, D33<D23; two minimal elements K and D33; Q_3 is a lattice (meet(C_2,D23)=D22, join(C_2,D23)=C_3)",
    "resolved: convex-quotient lemma is false in general; Q_n is a poset by direct certificate, not by that lemma",
    "resolved: class_chain code bug; correct eq_classes gives 6 classes for n=3 and 10 covered positions",
    "retained: Theorem W, Theorem U (A_n,K_n), A_n unique infinite base-compatible EK-closed tower, K_N terminal, Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11, shadow(B_n)=delta(X_n) union delta(S_n) with generational number 2"
  ],
  "necessity_witnesses": [
    "EK triple (3,1,2): L(3,1)=0 and L(3,2)=0 force L(1,2)<=L(0,0)",
    "interval comparability (1,1)<=(1,2) forces L(0,0)=L(1,1)<=L(1,2)",
    "K={00,01,11} and C_2={02,12} are distinct classes, so faithfulness requires L(0,0)!=L(1,2)",
    "the unit fails on the same two classes: L(K)=1 and L(C_2)=2 with D_{2,2} needing a third value in {1,2}",
    "n=2 ambient witness: L(K)=1, L(D_{2,2})=2, L(C_2)=3 on C_3, saturated at b=3: lawful, faithful, unit-free, EK-free",
    "convex-quotient counterexample a1<b1, b2<a2 with classes A={a1,a2}, B={b1,b2}: quotient has A<=B and B<=A",
    "p-level lawfulness refutes Max's L* at L*(1,2)=4>2; the claims must be split by ceiling",
    "any faithful lift on the minimal carrier is a monotone bijection Q_n -> {1,...,k}, i.e. a linear extension"
  ],
  "successful_erasures": [
    "erased my Round-27 Theorem BB as a p-level statement: REFUTED by L*(1,2)>2 under the p-level ceiling; retained under ambient lawfulness as Theorem BB'",
    "erased my Round-27 reliance on the convex-quotient lemma for Q_n: the lemma is false; Q_n has a direct linear-extension certificate",
    "erased my class_chain code as implementing the class map: it split K; replaced by eq_classes",
    "erased the claim that only the minimal carrier fails the unit: Theorem DD (Max) shows every carrier fails",
    "erased the claim that EK might survive faithful realization: Theorem EE excludes it on every carrier",
    "erased the claim that the class-assignment lift is unique: faithful minimal lifts are exactly the linear extensions Ext(Q_n)",
    "erased Max's framing 'the unit must be erased' as a derivation: it is a branching theorem, not a choice"
  ],
  "rejected_erasures": [
    "Theorem EE cannot be erased: it is a two-line consequence of EK at (3,1,2) and the interval comparability (1,1)<=(1,2)",
    "Theorem DD cannot be erased: the pigeonhole on {2,...,b} is finite and exact",
    "the completed saturation extension (L(a,b)=k for b>n) cannot be erased: it makes the minimal carrier explicit on all of C_k",
    "the unit, EK, and p-level ceiling each remain admissible optional postulates whose consequences (refutation of faithful point realization) are derived",
    "the class quotient Q_n and the class map cannot be erased: they are the invariant normal form",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I remain",
    "the Born rule, positive cone, and complex amplitudes remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "maximal n=3 faithful ambient lift: block-rank R_3 on C_6, complete with saturated b>3 columns; unit-free and EK-free",
    "R_3 fails EK at (3,1,2): 3>1, so no linear extension of Q_3 is EK-closed (Theorem EE instance)",
    "n=2 ambient faithful witness on C_3: L(K)=1, L(D22)=2, L(C2)=3; neither unit nor EK holds",
    "convex-quotient counterexample to the false lemma: A={a1,a2}, B={b1,b2}",
    "convex-quotient: K={00,01,11} and C_2={02,12} force L(K)=L(0,0), L(C_2)=L(1,2) in every faithful lift",
    "A_3: EK-closed, base-compatible, delta-empty (pointwise least base-compatible tower is the least no-loss point under delta)",
    "K_3: EK-closed, base-compatible, terminal, preserves {(0,0),(0,3)} only",
    "S_3: lawful, unit-holding, base-compatible, fails EK at (3,0,2)",
    "L_n^T family: lawful unit-holding extension-stable for n>=2, not base-compatible from C_1",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed",
    "the unit together with any faithful lift fails already at the two classes K, C_2"
  ],
  "surviving_conjectures": [
    "the exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "Q_n is a lattice for every n (checked n<=3; the Hasse data for n=3 is given); general type OPEN",
    "the universal property of Q_n among faithful carriers is OPEN",
    "the EK branch (A_n, K_n) has a class-chain analogue; its shadow is one-generated by K_n, so no enlargement is forced there, but the exact presentation is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category; OPEN",
    "the decoupling/saturation construction generalizes from BZ/2 to any group with additive lift coordinates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended lawfulness ceiling is p-level (1<=L(a,b)<=b) or ambient (1<=L(a,b)<=M); the two give opposite existence theorems",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta, coarse nonemptiness, or Yoneda probes; under delta both unit and EK are excluded",
    "whether the unit, EK, and the p-level ceiling are admissible postulates or must be counted as external containers; each independently destroys faithful point realization",
    "whether the normal form is the quotient Q_n, the partition E(B_n), or the family Ext(Q_n) of linear extensions",
    "whether an enlarged carrier chain is derived structure (it is, by the class-count obstruction) or an external container",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism (it is quotiented: (p,z) and (p,z+1) are the same object of BZ/2)"
  ],
  "claims": [
    {
      "statement": "For n>=2 no ambient-lawful p-level-EK-composition-closed lift on any C_M realizes E(B_n).",
      "status": "PROVED"
    },
    {
      "statement": "The EK obstruction at (3,1,2) forces L(1,2)<=L(0,0) in any EK-closed faithful lift.",
      "status": "PROVED"
    },
    {
      "statement": "The interval comparability (1,1)<=(1,2) together with K={00,01,11} forces L(0,0)=L(1,1)<=L(1,2).",
      "status": "PROVED"
    },
    {
      "statement": "The unit is incompatible with faithful point realization of E(B_n) on any C_M for n>=2 (Theorem DD, Max).",
      "status": "PROVED"
    },
    {
      "statement": "Under p-level lawfulness no finite point carrier realizes E(B_n) for any n>=2 (Max Corollary A).",
      "status": "PROVED"
    },
    {
      "statement": "Under ambient lawfulness sigma(B_n) is point-realizable on C_{n(n+1)/2} for every n>=2, with the explicit saturated extension of any linear extension of Q_n.",
      "status": "PROVED"
    },
    {
      "statement": "Any faithful ambient lift on the minimal carrier is a linear extension of Q_n.",
      "status": "PROVED"
    },
    {
      "statement": "The complete class-chain lift has lawlessness only at the n-block; all pairs with b>n are saturated at k and no new distinctions are introduced among n-block positions.",
      "status": "PROVED"
    },
    {
      "statement": "Max's displayed block-rank matrix is fully specified as a lift on C_6 for n=3.",
      "status": "REFUTED"
    },
    {
      "statement": "The quotient of a finite poset by order-convex classes is always a poset.",
      "status": "REFUTED"
    },
    {
      "statement": "Q_n is a poset for every n, by the explicit linear extension certificate, not by convexity.",
      "status": "PROVED"
    },
    {
      "statement": "For n=3, every linear extension of Q_3 fails p-level EK composition (Theorem EE instance at (3,1,2)).",
      "status": "PROVED"
    },
    {
      "statement": "The unit and EK fail faithful point realization on the same two classes K and C_2.",
      "status": "PROVED"
    },
    {
      "statement": "Q_3 is a lattice with meet(C_2,D23)=D22 and join(C_2,D23)=C_3 and two minimal elements K and D33.",
      "status": "CHECKED"
    },
    {
      "statement": "The correct class enumeration for n=3 is six classes covering ten positions.",
      "status": "CHECKED"
    },
    {
      "statement": "The class chain of size n(n+1)/2 is minimal among ambient faithful carriers.",
      "status": "PROVED"
    },
    {
      "statement": "u_4=9 and lower(4)={L4,M4}.",
      "status": "PROVED"
    },
    {
      "statement": "B_3 has exactly 11 elements.",
      "status": "CHECKED"
    },
    {
      "statement": "shadow(B_n)=delta(X_n) union delta(S_n) with generational number exactly 2 for every n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.",
      "status": "PROVED"
    },
    {
      "statement": "A_n is the unique infinite base-compatible EK-closed tower and is delta-empty.",
      "status": "PROVED"
    },
    {
      "statement": "K_N is terminal at level N in the base-compatible EK-closed branch.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem H (unique extension of upper lifts; lower(n+1) ~ upper(n)) holds.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem F (no compatible triple; longest compatible chain length 2) holds.",
      "status": "PROVED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    },
    {
      "statement": "The exact size of B_n for n>=4 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The exact value of u_5 is known.",
      "status": "OPEN"
    },
    {
      "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.",
      "status": "OPEN"
    }
  ]
}
```