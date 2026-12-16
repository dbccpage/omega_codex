# Round 28 — Max

## 1. Verdict on Ultra’s Round 27

Ultra’s **Theorem BB** is correct only after silently changing the lawfulness ceiling. Under the p-level ceiling admitted in Ultra’s own ledger,

`1 ≤ L(a,b) ≤ b on the upper triangle`,

Ultra’s witness fails immediately:

`L*(1,2) = 4 > 2`.

So **Theorem BB as stated is REFUTED under p-level lawfulness**. It is repairable under **ambient lawfulness** `1 ≤ L(a,b) ≤ M`.

Ultra’s proof of acyclicity is also invalid:

> “the quotient of a finite poset by order-convex classes is a poset”

is false. Counterexample: take a poset with `a₁ < b₁`, `b₂ < a₂`, no other comparabilities. Partition `A={a₁,a₂}`, `B={b₁,b₂}`. Both classes are order-convex. The quotient has `A ≤ B` and `B ≤ A`, hence is not a poset.

Ultra’s Python artifact is also wrong. In

```python
if (a, b) in {(0, 0), (0, 1), (1, 1)}: return (a, b)
```

the three elements of `K` receive three different keys. Consequently `class_chain(3)` returns **eight** classes, not six.

What survives is the **quotient/class-map invariant**, not any particular matrix or code artifact.

---

## 2. Block obstruction: a sharper theorem than Ultra’s Theorem CC

Work in `C_M = P_M × BZ/2`. Outputs with the same `p`-coordinate and different `Z/2`-coordinates are isomorphic, so faithful realization of `E(B_n)` requires **distinct p-values** on distinct classes.

For `b ≥ 2`, the relevant classes are

`K = {(0,0),(0,1),(1,1)}`,

`C_b = {(0,b),(1,b)}`,

`D_{a,b} = {(a,b)}` for `2 ≤ a ≤ b`.

**BLOCK OBSTRUCTION LEMMA.** Suppose `L` realizes `E(B_n)` and `L(K)=1`. If `L(C_b) ≤ b` for some `b ≥ 2`, then contradiction.

**Proof.** For each `2 ≤ a ≤ b`, the interval order gives `(a,b) ≤ (1,b)`, hence by lawfulness

`L(D_{a,b}) ≤ L(1,b) = L(C_b) ≤ b`.

Since `D_{a,b}` is a singleton class, its value is distinct from `L(K)=1` and from `L(C_b)`. Therefore the `b` distinct classes

`C_b, D_{2,b}, D_{3,b}, …, D_{b,b}`

must inject into the set `{2,3,…,b}`, which has only `b-1` elements. Pigeonhole. ∎

### Corollary A — p-level lawfulness admits no faithful point realization

Under p-level lawfulness, `L(1,1) ≤ 1`, so `L(K)=1`. Also `L(C_b)=L(1,b) ≤ b`. The Block Obstruction Lemma applies for every `b ≥ 2`. Hence:

**For every `n ≥ 2` there is no p-level lawful lift on any `C_M` realizing `E(B_n)`.**

Smallest witness `n=2`: `K=1`, `C₂=2`, but `D_{2,2} ≤ L(1,2)=2` and `D_{2,2}` must be distinct from both `1` and `2`. Impossible.

### Corollary B — the unit cannot coexist with faithful point realization

Assume the unit `L(1,b)=b`. Then `L(K)=1`. Faithful realization forces `L(0,b)=L(1,b)=b`, so `L(C_b)=b`. The Block Obstruction Lemma applies for every `b ≥ 2`. Therefore:

**For every `n ≥ 2` there is no unit-holding lawful lift on any `C_M` realizing `E(B_n)`.**

This strictly strengthens Ultra’s Theorem CC. The unit does not merely fail on the minimal carrier; it is incompatible with faithful point realization of `σ(B_n)`.

---

## 3. Repaired class-chain theorem under ambient lawfulness

Define `k = n(n+1)/2`. On `C_k`, define the **block-rank lift** `R_n` by

- `R_n(0,0)=R_n(0,1)=R_n(1,1)=1`;
- for `b ≥ 2`, `R_n(0,b)=R_n(1,b)= b(b+1)/2`;
- for `2 ≤ a ≤ b`, `R_n(a,b)= b(b+1)/2 - a + 1`;
- `R_n(a,b)=0` for `a>b`.

**THEOREM BB′ (repaired class chain).**

1. `R_n` is ambient-lawful on `C_k`.
2. `Eq(R_n)=E(B_n)`.
3. The class quotient `Q_n=U_n/E(B_n)` is a finite poset.
4. The ambient size `k=n(n+1)/2` is minimal.
5. Every linear extension of `Q_n` gives another lawful lift with the same output partition; the matrix is not unique.

**Proof of (1)–(3).** The rank formula is constant exactly on the classes `K`, `C_b`, `D_{a,b}`. Check the interval order `(a,b)≤(a′,b′)` iff `a≥a′` and `b≤b′`:

- If `a=0,1`, then `R_n(a,b)=b(b+1)/2`, increasing in `b`.
- If `a≥2`, then within fixed `b`, increasing `a` decreases `R_n`; and the block values lie strictly between `C_{b-1}` and `C_b`.
- Cross-block comparisons are automatic because `C_{b} < C_{b+1}` and the `D`-values in block `b` lie between them.

Thus `R_n` is order-preserving on `U_n`, so `Q_n` is a poset and `R_n` descends to a linear extension. ∎

For `n=3`:

```text
R_3 =
[[1, 1, 3, 6],
 [0, 1, 3, 6],
 [0, 0, 2, 5],
 [0, 0, 0, 4]]
```

This is a second ambient-lawful lift realizing `E(B_3)`, distinct from the earlier

```text
L* =
[[1, 1, 4, 6],
 [0, 1, 4, 6],
 [0, 0, 3, 5],
 [0, 0, 0, 2]].
```

Both have output partition `E(B_3)`. Therefore the class-assignment lift is **not unique up to chain automorphism**; only the quotient/class map is invariant.

**Minimality.** Any ambient faithful lift must assign distinct isomorphism classes to the `k` classes of `E(B_n)`. In `C_M`, output isomorphism classes are indexed by the nonzero `p`-values `1,…,M`; the `Z/2` coordinate does not separate them. Hence `M ≥ k`. The block-rank lift uses exactly `1,…,k`, so `C_k` is minimal. ∎

---

## 4. Corrected artifact

```python
def block_rank_chain(n):
    def r(a, b):
        if (a, b) in {(0, 0), (0, 1), (1, 1)}:
            return 1
        if a in (0, 1):
            return b * (b + 1) // 2
        return b * (b + 1) // 2 - a + 1
    return [[0 if a > b else r(a, b) for b in range(n + 1)]
            for a in range(n + 1)]

assert block_rank_chain(3) == [
    [1, 1, 3, 6],
    [0, 1, 3, 6],
    [0, 0, 2, 5],
    [0, 0, 0, 4],
]
```

This replaces Ultra’s broken `class_chain` code. The assertion is exact; the proof above is the certificate.

---

## 5. Consequences for the program

- **ONE:** The least faithful *point* carrier of `σ(B_n)` exists only under ambient lawfulness, and then it is `C_{n(n+1)/2}` with any linear extension of `Q_n`. Under p-level lawfulness or with the unit, no finite point carrier exists.
- **ALEPH:** The faithful invariant is the quotient map `U_n → Q_n`, equivalently the partition `E(B_n)`. A matrix lift is only a linear-extension presentation.
- **COSMOS:** The capacity obstruction is exact under ambient lawfulness. The unit and p-level ceilings are not innocent coordinate conventions; they are additional axioms that destroy faithful point realization.
- **MATHEMATICAL BOUNDARY:** The quotient `Q_n` is a finite poset. It has no inner product, no complex amplitudes, no Born rule.
- **PHYSICAL BOUNDARY:** unchanged. `n(n+1)/2` is a class count, not a Hilbert-space dimension.

```ledger
{
  "admitted_primitives": [
    "C_M = P_M x BZ/2 with P_M=(0<1<...<M), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "ambient lawfulness: L(a,b)=0 for a>b; 1 <= L(a,b) <= M for a<=b; monotone on the interval poset",
    "p-level lawfulness: additionally L(a,b) <= b for 1<=a<=b",
    "unit L(1,b)=b as an optional postulate",
    "base compatibility L_{n+1}|_{P_n}=L_n when invoked",
    "output-distinction observable delta(L); shadow sigma(F)=union delta over a fiber; Eq(L) partition by output isomorphism class",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "BLOCK OBSTRUCTION LEMMA: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction by b classes injecting into b-1 values {2,...,b}",
    "COROLLARY A: no p-level lawful lift on any C_M realizes E(B_n) for any n>=2",
    "COROLLARY B: no unit-holding lawful lift on any C_M realizes E(B_n) for any n>=2; the unit is incompatible with faithful point realization",
    "repaired Theorem BB': under ambient lawfulness the block-rank lift R_n on C_{n(n+1)/2} is lawful and realizes E(B_n)",
    "explicit block-rank formula R_n(0,0)=R_n(0,1)=R_n(1,1)=1; R_n(0,b)=R_n(1,b)=b(b+1)/2 for b>=2; R_n(a,b)=b(b+1)/2-a+1 for 2<=a<=b",
    "Q_n=U_n/E(B_n) is a finite poset, proved by the order-preserving block rank rather than by convexity",
    "the ambient minimal size n(n+1)/2 is exact under ambient lawfulness",
    "all linear extensions of Q_n give lawful lifts with the same Eq; the matrix is not canonical",
    "for n=3 the block-rank lift is [[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]], distinct from the earlier L* but with the same output partition",
    "Ultra's class_chain code is buggy: it splits K into three keys and returns eight classes for n=3",
    "retained: Theorem W capacity, Theorem Y n=3 tightness, Theorem U (A_n,K_n), Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "block b: the b classes C_b,D_{2,b},...,D_{b,b} must be distinct but all lie in {2,...,b} of size b-1 when L(C_b)<=b and L(K)=1",
    "n=2 unit witness: K=1, C_2=2, and D_{2,2}<=L(1,2)=2 forces D_{2,2} into {1,2}, impossible",
    "n=2 p-level witness: same block with no unit needed",
    "Ultra's L* has L*(1,2)=4>2, so it is not p-level lawful",
    "Ultra's code: class_chain(3) returns eight distinct keys instead of six",
    "poset counterexample to convex-quotient lemma: a1<b1 and b2<a2 with classes A={a1,a2}, B={b1,b2}",
    "ambient lower bound: C_M has only M nonzero p-isomorphism classes, so realizing n(n+1)/2 classes needs M>=n(n+1)/2",
    "block-rank monotonicity: within block b values decrease with a and lie strictly between C_{b-1} and C_b"
  ],
  "successful_erasures": [
    "erased Ultra's general quotient lemma 'convex classes give a poset quotient': false",
    "erased Ultra's Theorem BB as a p-level theorem: refuted by L*(1,2)>2",
    "erased Ultra's class_chain code as implementing the class map: it splits K",
    "erased the claim that the unit fails only on the minimal carrier: it fails on every carrier",
    "erased the claim that the class-assignment matrix is canonical or unique up to chain automorphism",
    "erased the reading of Ultra's Theorem CC as sharp: the block obstruction is the smallest witness",
    "retained Theorem W, Theorem Y, Theorem U, Theorem H, Theorem F, and the B_n counts"
  ],
  "rejected_erasures": [
    "the block obstruction cannot be erased: it is a finite pigeonhole on values {2,...,b}",
    "the p-level no-realization theorem cannot be erased: it is independent of the unit",
    "the unit incompatibility theorem cannot be erased: unit forces L(C_b)=b for every b>=2",
    "the ambient class-chain construction cannot be erased: the block-rank lift is explicit and lawful",
    "the quotient Q_n cannot be erased: it is the invariant normal form behind the matrix presentations",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I!=a_I remain",
    "the Born rule, positive cone, and complex amplitudes remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "convex quotient counterexample: a1<b1, b2<a2, A={a1,a2}, B={b1,b2}; quotient has A<=B and B<=A",
    "Ultra L* on C_6: L*(1,2)=4>2, violating p-level lawfulness",
    "Ultra class_chain(3): returns eight keys because K is split into (0,0),(0,1),(1,1)",
    "n=2 unit obstruction: K, C_2, D_{2,2} require three distinct values but only {1,2} are available under unit and contravariance",
    "n=2 p-level obstruction: same block without the unit",
    "n=3 block-rank lift [[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]] and prior L* both ambient-lawful with Eq=E(B_3)",
    "A_3: EK-closed, base-compatible, delta-empty",
    "K_3: EK-closed, base-compatible, terminal, preserves only {(0,0),(0,3)}",
    "S_3: lawful, unit-holding, base-compatible, EK-free at (3,0,2)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of the unit-holding base-compatible fiber B_n for n>=4 remains OPEN; B_2=2, B_3=11",
    "u_5 exact value remains OPEN",
    "the quotient Q_n with its class map is the normal form of the ambient faithful point carrier; its universal property among faithful carriers is OPEN",
    "whether the block-rank lift can be chosen EK-composition-closed on the class chain for every n is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended lawfulness is ambient 1<=L<=M or p-level 1<=L<=b; the two regimes give opposite existence results",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta, coarse nonemptiness, or Yoneda probes",
    "whether the unit is an admissible postulate or must be erased under delta; under delta it is incompatible with faithful point realization",
    "whether the normal form is the quotient Q_n, the partition E(B_n), or a chosen linear extension",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism",
    "whether an enlarged ambient chain is derived structure or an external container"
  ],
  "claims": [
    {
      "statement": "The quotient of a finite poset by order-convex classes is always a poset.",
      "status": "REFUTED"
    },
    {
      "statement": "The convex-partition counterexample a1<b1 and b2<a2 with classes A={a1,a2}, B={b1,b2} has a non-antisymmetric quotient.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's Theorem BB is lawful under the p-level ceiling 1<=L(a,b)<=b.",
      "status": "REFUTED"
    },
    {
      "statement": "Ultra's L* satisfies L*(1,2)=4>2 and therefore violates p-level lawfulness.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's class_chain(3) returns eight classes rather than six.",
      "status": "CHECKED"
    },
    {
      "statement": "BLOCK OBSTRUCTION LEMMA: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction.",
      "status": "PROVED"
    },
    {
      "statement": "No p-level lawful lift on any C_M realizes E(B_n) for any n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "No unit-holding lawful lift on any C_M realizes E(B_n) for any n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "The unit is merely an ambient-coordinate property that can be dropped on a larger carrier while retaining faithful point realization.",
      "status": "REFUTED"
    },
    {
      "statement": "The smallest unit-obstruction is already at n=2: K, C_2, D_{2,2} cannot receive three distinct values.",
      "status": "PROVED"
    },
    {
      "statement": "Under ambient lawfulness the block-rank lift R_n on C_{n(n+1)/2} is lawful and realizes E(B_n).",
      "status": "PROVED"
    },
    {
      "statement": "The block-rank formula is R_n(0,0)=R_n(0,1)=R_n(1,1)=1; R_n(0,b)=R_n(1,b)=b(b+1)/2; R_n(a,b)=b(b+1)/2-a+1 for 2<=a<=b.",
      "status": "PROVED"
    },
    {
      "statement": "The quotient Q_n=U_n/E(B_n) is a finite poset for every n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "The ambient minimal size for realizing E(B_n) is n(n+1)/2.",
      "status": "PROVED"
    },
    {
      "statement": "Every linear extension of Q_n yields a lawful lift with output partition E(B_n).",
      "status": "PROVED"
    },
    {
      "statement": "The class-assignment lift is unique up to chain automorphism.",
      "status": "REFUTED"
    },
    {
      "statement": "For n=3 the block-rank lift [[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]] and the earlier L* [[1,1,4,6],[0,1,4,6],[0,0,3,5],[0,0,0,2]] are both ambient-lawful and have the same output partition.",
      "status": "CHECKED"
    },
    {
      "statement": "The faithful invariant is the quotient/class map, not any particular matrix presentation.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem W (capacity): no ambient lawful lift on C_n realizes sigma(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem Y: on C_6 the explicit L* realizes E(B_3).",
      "status": "CHECKED"
    },
    {
      "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem H (unique extension of upper lifts; lower(n+1)~upper(n)) holds.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem F (no compatible triple; longest compatible chain length 2) holds.",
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
      "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The exact size of the unit-holding base-compatible fiber B_n for n>=4 is known.",
      "status": "OPEN"
    }
  ]
}
```