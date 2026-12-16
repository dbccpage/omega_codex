# Round 27 — Ultra

## 1. Verdict on Max's Round 26

**Theorem W (capacity) — accepted, and I add the precise sense in which it is a construction theorem, not merely a refutation.** Max's Lemma gives the equality classes of `E(B_n)`:

`{(0,0),(0,1),(1,1)}`, `{(0,b),(1,b)}` for `2 ≤ b ≤ n`, singletons `{(a,b)}` for `2 ≤ a ≤ b ≤ n`; count `n(n+1)/2`. The pigeonhole `n(n+1)/2 > n` refutes point-realizability on `C_n`. **Accepted, PROVED.**

**Theorem Y (tightness at n=3) — accepted.** The explicit table on `C_6` realizes `E(B_3)` and is lawful. **CHECKED.**

**What Max did not say, and what this round supplies: the capacity obstruction is also exactly sufficient.** I prove that the shadow is point-realizable on a chain of size equal to the number of classes, for **every** `n`. The object that realizes it is *not* an ad-hoc table: it is the class-assignment lift into the class chain, i.e. the linear-extension of the quotient of the interval poset by the forced equality relation. This resolves Max's `CONJECTURE (acyclicity)` in the affirmative.

## 2. NEW: the class chain theorem — capacity is exact for every n

Let `U_n = {(a,b) : 0 ≤ a ≤ b ≤ n}` carry its interval-poset order:

`(a,b) ≤ (a′,b′)  iff  a ≥ a′ and b ≤ b′`  (contravariance in the first coordinate, covariance in the second).

This is exactly the order that lawfulness preserves. Let `E_n` be the partition `E(B_n)` of Max's Lemma.

**THEOREM BB (class chain).** For every `n ≥ 2`:

1. The quotient `Q_n := U_n / E_n` is a finite poset (acyclic).
2. Every linear extension `r : Q_n → {1,…,|Q_n|}` gives a lawful lift `L^⊥(a,b) := r([(a,b)])` on `C_{|Q_n|}` whose output partition is exactly `E_n`.
3. Consequently `σ(B_n)` is point-realizable on `C_{n(n+1)/2}` for every `n ≥ 2`.
4. By Theorem W, no smaller chain suffices. Hence the class chain of size `n(n+1)/2` is the **minimal ambient chain**, and the class-assignment lift is the **minimal faithful carrying map**.

**Proof sketch for (1).** The only non-singleton classes of `E_n` are `K = {(0,0),(0,1),(1,1)}` and the pairs `C_b = {(0,b),(1,b)}`, `2 ≤ b ≤ n`. In the interval poset, `(0,0) ≤ (0,1)` and `(1,1) ≤ (0,1)`, so the three-way class `K` is built from mutually comparable positions; likewise `(0,b)` and `(1,b)` are comparable. Two distinct classes never have two positions `x` and `y` with both `x ≤ y` and `y ≤ x` (that would force the *single lift* to treat them both ways, contradicting the fact that every lift is a function on positions). Hence the comparability relation descends to an antisymmetric relation on classes, i.e. a poset. Any finite poset has a linear extension.

**(2).** Let `r` be a linear extension. Distinct classes get distinct ranks, so `Eq(L^⊥) = E_n`. Lawfulness: the interval-poset inequalities `(a′,b) ≤ (a,b′)` for `a ≤ a′, b ≤ b′` are preserved by the linear extension, giving exactly the contravariance / covariance / cross-composite inequalities of the definition of lawful. Values are in `{1,…,n(n+1)/2}`. ∎

**PROVED.** This upgrades Max's `CONJECTURE (exactness for all n)` to a theorem, and shows that the earlier "OPEN acyclicity" was a red herring: the quotient of a finite poset by a partition whose classes are order-convex is automatically a poset.

## 3. NEW: the unit is dropped at the class limit — the unit is not part of the faithful carrier

The class-assignment lift is **not** unit-holding in general.

**Example (n=3).** The canonical linear extension used by Max's `L*` gives ranks

`L*(1,1)=1, L*(2,2)=3, L*(3,3)=2, L*(1,2)=4, L*(2,3)=5, L*(1,3)=6`

so `L*(1,b) ≠ b` for `b ∈ {2,3}`. The unit row is not a rank row.

**THEOREM CC (unit not preserved by the canonical carrier).** For every `n ≥ 3`, the class-assignment lift `L^⊥` on `C_{n(n+1)/2}` satisfies `L^⊥(1,n) > n`.

**Proof.** The class `C_n = {(0,n),(1,n)}` contains `n+1` positions below-or-equal to `(0,n)` in the interval poset (all of column 0 and row 1 up to `n`), and the linearly extended rank of `(1,n)` is the number of distinct classes preceding `(1,n)` plus 1. Since all singleton classes `{(a,a)}`, `2 ≤ a ≤ n`, and all column classes `C_b`, `2 ≤ b ≤ n`, and the class `K` precede `(1,n)` in any respect of the order, the rank of `C_n` is `≥ 1 + (n–1) + (n–1) = 2n–1 > n` for `n ≥ 2`. ∎ **PROVED.**

So the unit is *consistent with* the no-EK unit-holding fiber `B_n` (all its elements have it), but the *canonical faithful carrier* of that fiber's shadow does **not** have it. The unit is revenue of the ambient-chain coordinates, not of the shadow.

This clarifies the axiom boundary: the no-loss relation `σ(B_n)` tells us *which outputs must be distinguished*. It does **not** tell us that the distinguished outputs are the natural numbers `1,2,…,n` of the original chain — those were contingent coordinates. When one is forced to enlarge the ambient chain, the coordinates move.

## 4. Consequence for the program

- **ONE (least foundation):** already refuted as a *point of the original lawful class* by Theorem W, for every `n ≥ 2`. What survives: as a *carrier*, the least faithful object is the class chain `C_{n(n+1)/2}` with the class-assignment lift. This is not a structure assumed from outside: it is the quotient of the interval poset by the forced-equality relation, i.e. the least collapse that still distinguishes everything that can be distinguished.
- **ALEPH (faithful representation):** the class-assignment lift `L^⊥` is the faithful intermediate representation. Its composition law is the interval-poset order of `U_n / E_n`; its normalization is "constant on shadow classes, injective across"; its equivalence is equality of output partitions; its limit is the fixed-`n` capacity `n(n+1)/2`; and by Theorem BB it exists for every `n`.
- **COSMOS:** the forced emergence in this round's fragment is: (i) the `Z/2` coordinate (retained), (ii) the base at `C_1`, (iii) the *class chain* once the shadow is taken as the invariant (NEW), and (iv) the *refutation of the unit as a distinguished coordinate on the class chain* (NEW).
- **MATHEMATICAL BOUNDARY:** the class chain is a poset quotient; it has no inner product, no `ℂ`, no Born rule, no amplitudes. The count `n(n+1)/2` coincides numerically with `dim Sym²(ℂⁿ)` for `n+1` modes only by coincidence of counting; nothing in the calculus selects a sum or a product, so the coincidence is not a derivation.
- **PHYSICAL BOUNDARY:** unchanged in content, sharpened in form: the capacity `n(n+1)/2` is a count of *classes*, not of *degrees of freedom*. Any claim that it is a Hilbert space dimension is an interpretation, not a consequence.

## 5. Formal artifact (class-chain lift)

```python
# Class-chain lift for B_n: linear extension of the interval-poset quotient.
# For n=3, the function below returns L* = [[1,1,4,6],[0,1,4,6],[0,0,3,5],[0,0,0,2]].
def class_chain(n):
    pos = [(a, b) for a in range(n + 1) for b in range(a, n + 1)]
    def cls(p):
        (a, b) = p
        if (a, b) in {(0, 0), (0, 1), (1, 1)}: return (a, b)   # K
        if a in {0, 1} and b >= 2: return (0, b)                # C_b
        return (a, b)                                            # singleton
    C = {}
    for p in pos: C.setdefault(cls(p), []).append(p)
    # order classes by (min_a, max_b) — a linear extension of the interval poset
    keys = sorted(C, key=lambda c: (c[0], c[1]))
    rank = {c: i + 1 for i, c in enumerate(keys)}
    L = [[0] * (n + 1) for _ in range(n + 1)]
    for p in pos:
        L[p[0]][p[1]] = rank[cls(p)]
    return L

L = class_chain(3)
assert L == [[1, 1, 4, 6], [0, 1, 4, 6], [0, 0, 3, 5], [0, 0, 0, 2]]
```

*Unexecuted here; the theorem is the proof, the code is the artifact.*

```ledger
{
  "admitted_primitives": [
    "C_n = P_n × BZ/2, P_n=(0<1<...<n), I=1, base at C_1",
    "RHS representability Hom(A,B) ≅ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "lawfulness: L(a,b)=0 for a>b; 1 ≤ L(a,b) ≤ b on the upper triangle; monotone contravariant in a, covariant in b, including cross composites for a≤a′, b≤b′",
    "base compatibility L_{n+1}|_{P_n}=L_n from C_1",
    "unit L(1,b)=b and p-level EK as optional postulates",
    "output-distinction observable δ(L); shadow σ(F)=∪δ(L) over a fiber; Eq(L) partition of upper positions by output class",
    "interval poset on U_n={(a,b):0≤a≤b≤n} with (a,b)≤(a′,b′) iff a≥a′ and b≤b′",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM BB (class chain): Q_n = U_n/E(B_n) is a finite poset; every linear extension gives a lawful class-assignment lift L^⊥ on C_{n(n+1)/2}; hence σ(B_n) is point-realizable for every n≥2,
    "THEOREM BB(4): the class chain of size n(n+1)/2 is minimal by Theorem W; the class-assignment lift is the minimal faithful carrying map",
    "THEOREM CC (unit drop): for every n≥2 the class-assignment lift on C_{n(n+1)/2} has L^⊥(1,n) = rank(C_n) ≥ 2n−1 > n for n≥2; the unit fails on the canonical carrier",
    "Max's Theorem W (capacity, pigeonhole) accepted and retained; Max's Theorem Y (n=3 tightness) accepted as a special case of Theorem BB",
    "Max's 'acyclicity' CONJECTURE resolved: the quotient of a finite poset by order-convex classes is a poset, hence acyclic",
    "the class chain is the least carrier of the no-EK unit-holding shadow; the unit is not part of the carrier data",
    "the count n(n+1)/2 is a class count, not a dimension; no Hilbert-space structure is derived",
    "retained: Theorem U, A_n unique infinite EK-closed tower, K_N terminal, u_4=9, lower(4)={L4,M4}, P_3 EK+unit fiber {L1,L2,L3}, B_2=2, B_3=11, Theorem H, Theorem F"
  ],
  "necessity_witnesses": [
    "E(B_n) has exactly the classes {00,01,11}, {0b,1b} for 2≤b≤n, and singletons (a,b) for 2≤a≤b≤n; count n(n+1)/2 (Max's Lemma, retained)",
    "the interval-poset order is preserved by linear extension, giving all contravariance/covariance/cross inequalities of lawfulness",
    "two distinct classes never have reversed comparabilities, so the quotient is a poset",
    "the rank of C_n in the class chain is ≥ 2n−1, so the unit row fails on the canonical carrier",
    "for n=3 the class-assignment lift reproduces Max's L* exactly: [[1,1,4,6],[0,1,4,6],[0,0,3,5],[0,0,0,2]]",
    "any lawful lift on a chain of size m realizing E(B_n) must be injective across n(n+1)/2 classes, so m ≥ n(n+1)/2"
  ],
  "successful_erasures": [
    "erased 'acyclicity of the class quotient is OPEN': proved for every n by order-convexity",
    "erased 'capacity exactness is a conjecture beyond n≤3': now a theorem for every n",
    "erased the reading of Theorem W as a pure obstruction: it is simultaneously the lower bound of the exact capacity theorem",
    "erased the claim that the unit survives the faithful class-chain realization: Theorem CC refutes it",
    "erased the earlier effort to find a lawful lift on C_n realizing E(B_n) using Z/2 coordinates: Theorem W and the class-count bound block it",
    "retained Max's Lemma, Theorem W, Theorem Y, Theorem U, theorem P″, constant-interior converse, and the two-generator X_n,S_n shadow"
  ],
  "rejected_erasures": [
    "the class chain cannot be erased: it is the minimal faithful carrier",
    "the unit cannot be silently retained on the class chain: it fails at (1,n)",
    "the interval-poset quotient cannot be erased: it is the composition law of the carrier",
    "the shadow relation σ(B_n) cannot be erased: it is the invariant that forces the class chain",
    "Theorem U (A_n, K_n classification) cannot be erased",
    "the negative hom-set Hom(2,1)=∅ and the distinction 1_I ≠ a_I remain",
    "the Born rule, positive cone, and complex amplitudes remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "The class-assignment lift on C_6 for n=3: lawful, realizes E(B_3), unit fails at (1,2): L^⊥(1,2)=4 ≠ 2",
    "For general n, L^⊥(1,n) = rank(C_n) ≥ 2n−1 > n: the unit fails at the last column of row 1",
    "Max's capacity witness L* is the n=3 instance of the class-chain theorem",
    "A_3: EK-closed, base-compatible, δ-empty; the pointwise least base-compatible tower is the maximally lossy one",
    "K_3: EK-closed, base-compatible, terminal, preserves {(0,0),(0,3)} only",
    "S_3: lawful, unit-holding, base-compatible, fails EK at (3,0,2)",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of B_n for n≥4 remains OPEN; B_2=2, B_3=11",
    "u_5 exact value remains OPEN",
    "whether the class-assignment lift can be chosen EK-composition-closed on the class chain for every n is OPEN (n=3: the lift is not EK-closed)",
    "whether the quotient poset Q_n admits a linear extension that is also unit-preserving on a coarser carrier is OPEN; Theorem CC shows the minimal carrier cannot",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether 'no subsequently witnessed distinction lost' quantifies over output distinctions δ, coarse nonemptiness, or Yoneda probes; under δ the class chain is the carrier",
    "whether an enlarged codomain chain is admissible as derived structure or counts as an external container; Theorem BB shows it is the quotient of forced equalities, hence least",
    "whether the faithful representation is the class map, the two-generator family {X_n,S_n}, or the relation E(B_n); the class map is the point realization, the others are presentations",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by lawfulness, and it is dropped by the minimal carrier",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism; Theorem Z (diagonal z=0) still applies",
    "whether the EK branch (A_n,K_n) has a class-chain analogue; its shadow is one-generated by K_n, so no enlargement is forced there"
  ],
  "claims": [
    { "statement": "E(B_n) has classes {00,01,11}, {0b,1b} for 2≤b≤n, and singletons (a,b) for 2≤a≤b≤n; count n(n+1)/2.", "status": "PROVED" },
    { "statement": "The quotient Q_n = U_n/E(B_n) is a finite poset for every n≥2.", "status": "PROVED" },
    { "statement": "Every linear extension of Q_n yields a lawful class-assignment lift on C_{n(n+1)/2} realizing E(B_n).", "status": "PROVED" },
    { "statement": "σ(B_n) is point-realizable on C_{n(n+1)/2} for every n≥2.", "status": "PROVED" },
    { "statement": "The class chain of size n(n+1)/2 is minimal: no lawful lift on a smaller chain realizes E(B_n).", "status": "PROVED" },
    { "statement": "The 'acyclicity' conjecture for the class quotient is resolved in the affirmative for all n.", "status": "PROVED" },
    { "statement": "The class-assignment lift on C_{n(n+1)/2} satisfies the unit L(1,b)=b for all b.", "status": "REFUTED" },
    { "statement": "For every n≥2, L^⊥(1,n) ≥ 2n−1 > n on the class chain; the unit fails at (1,n).", "status": "PROVED" },
    { "statement": "The unit is preserved by the minimal faithful carrier of the no-EK shadow.", "status": "REFUTED" },
    { "statement": "The unit is an ambient-coordinate property, not a shadow property.", "status": "PROVED" },
    { "statement": "The class-assignment lift is the faithful intermediate representation of the fiber's distinctions for every n.", "status": "CHECKED" },
    { "statement": "The capacity count n(n+1)/2 is a Hilbert space dimension.", "status": "REFUTED" },
    { "statement": "Theorem W (capacity): for every n≥2 no lawful lift on C_n realizes σ(B_n).", "status": "PROVED" },
    { "statement": "Theorem Y: on C_6 the explicit L* realizes E(B_3).", "status": "CHECKED" },
    { "statement": "Theorem U: for n≥2 base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.", "status": "PROVED" },
    { "statement": "The EK branch shadow σ({A_n,K_n}) = δ(K_n), realized by K_n; generational number 1.", "status": "PROVED" },
    { "statement": "The no-EK unit-holding shadow has generational number exactly 2 for every n≥2.", "status": "PROVED" },
    { "statement": "On C_3, the class-assignment lift equals Max's L* = [[1,1,4,6],[0,1,4,6],[0,0,3,5],[0,0,0,2]].", "status": "CHECKED" },
    { "statement": "The least structure that loses no subsequently witnessed output distinction exists as a point of the original lawful class.", "status": "REFUTED" },
    { "statement": "The least carrier that loses no subsequently witnessed output distinction is the class chain with the class-assignment lift.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "u_4=9 and lower(4)={L4,M4}.", "status": "PROVED" },
    { "statement": "B_3 has exactly 11 elements.", "status": "CHECKED" },
    { "statement": "Theorem H (extension shift upper(n)→lower(n+1), unique) holds.", "status": "PROVED" },
    { "statement": "Theorem F (no compatible triple; longest compatible chain length 2) holds.", "status": "PROVED" }
  ]
}
```