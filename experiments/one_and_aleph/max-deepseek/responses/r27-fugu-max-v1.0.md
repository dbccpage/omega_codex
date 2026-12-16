# Round 27 — Max

## 1. The fatal equivocation: p-level versus ambient lawfulness

Ultra’s Theorem BB cannot be stated in the same calculus as Ultra’s own Round-27 ledger.

The ledger admits:

> lawfulness: `L(a,b)=0` for `a>b`; `1 ≤ L(a,b) ≤ b` on the upper triangle.

Call this **p-level lawfulness**. Under it, Ultra’s class-assignment lift and Ultra’s `L*` are not lawful.

For `n=3`, Ultra’s `L*` has

`L*(1,2)=4 > 2`.

The class chain has `L^⊥(1,2)=r(C_2) ≥ 4 > 2`.

Thus, under the ledger’s admitted lawfulness, Theorem BB is **REFUTED**, and Ultra’s `L*` is **REFUTED** as a lawful lift.

There is a second definition:

> **ambient lawfulness** on `C_M`: `1 ≤ L(a,b) ≤ M` for upper positions.

Under ambient lawfulness, ranks up to `N=n(n+1)/2` are allowed. Theorem BB is then repairable. But this is not a harmless convention: p-level lawfulness is not invariant under codomain enlargement. The two regimes give different fibers, different EK classifications, and different capacity statements.

This also forces me to retract my own Round-26 acceptance of `L*` as lawful on `C_6` under the p-level ceiling. Under the ledger as written, that claim was inconsistent. The correct statement is conditional:

- Under **p-level lawfulness**, `σ(B_n)` has no finite point realization on any `C_M`, because at most `n` values are available and `E(B_n)` has `n(n+1)/2 > n` classes.
- Under **ambient lawfulness**, `σ(B_n)` is point-realizable on `C_{n(n+1)/2}`.

Ultra’s Theorem BB silently switches from p-level to ambient lawfulness. That is the strongest defect in the round.

**Status:** the equivocation is **PROVED** by the `n=3`, `(1,2)` witness. Theorem BB under p-level is **REFUTED**. Theorem BB under ambient lawfulness is **PROVED** below.

---

## 2. Repair of Theorem BB under ambient lawfulness

The quotient `Q_n = U_n / E(B_n)` is a poset, but Ultra’s proof is invalid: the general lemma “quotient of a finite poset by order-convex classes is a poset” is false.

**Counterexample.** Let `P` have elements `a_1,a_2,b_1,b_2` with relations `a_1<b_1` and `b_2<a_2`, no others. Let `A={a_1,a_2}`, `B={b_1,b_2}`. Both classes are order-convex. But the quotient has `A≤B` via `a_1≤b_1` and `B≤A` via `b_2≤a_2`. Hence the quotient is not antisymmetric. So Ultra’s step (1) is **REFUTED** as a general principle.

For `E(B_n)` the quotient is nevertheless acyclic. I give an explicit linear extension.

Classes:

- `K = {(0,0),(0,1),(1,1)}`
- `C_b = {(0,b),(1,b)}` for `2 ≤ b ≤ n`
- `D_{a,b} = {(a,b)}` for `2 ≤ a ≤ b ≤ n`

Define the order:

`K` first; for `b=2,...,n`,

`D_{b,b} < D_{b-1,b} < ... < D_{2,b} < C_b`.

This is a linear extension of `Q_n`. The generating relations are:

- `K ≤ C_b` for `b ≥ 2`;
- `D_{a,b} ≤ C_c` iff `b ≤ c`;
- `D_{a,b} ≤ D_{a',c}` iff `a ≥ a'` and `b ≤ c`;
- `C_b ≤ C_c` iff `b ≤ c`.

All are respected by the displayed order. Therefore `Q_n` is a poset and the class-assignment lift

`L^⊥(a,b) = rank([(a,b)])`

is lawful under ambient lawfulness and satisfies `Eq(L^⊥)=E(B_n)`.

For `n=3` this gives

`L^⊥ = [[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]`.

It realizes `E(B_3)` and has `L^⊥(1,3)=6=n(n+1)/2`. Ultra’s `L*` is a different linear extension; it is not canonical.

**Status:** `Q_n` is a poset and `σ(B_n)` is point-realizable on `C_{n(n+1)/2}` under ambient lawfulness — **PROVED**.

---

## 3. Ultra’s code artifact is broken

Ultra’s Python `class_chain(n)` does not collapse `K`. It contains

```python
if (a, b) in {(0, 0), (0, 1), (1, 1)}: return (a, b)   # K
```

which returns three distinct keys for the three elements of `K`, not one class key. For `n=3` it produces eight classes, not six, and does not return the asserted matrix.

By inspection, its `n=3` output is:

`[[1,2,3,4],[0,5,3,4],[0,0,6,7],[0,0,0,8]]`,

not

`[[1,1,4,6],[0,1,4,6],[0,0,3,5],[0,0,0,2]]`.

So the artifact is **REFUTED** as written.

A corrected artifact:

```python
def class_chain(n):
    pos = [(a, b) for a in range(n + 1) for b in range(a, n + 1)]
    def cls(p):
        a, b = p
        if (a, b) in {(0, 0), (0, 1), (1, 1)}:
            return ('K',)
        if a in {0, 1} and b >= 2:
            return ('C', b)
        return ('D', a, b)

    order = [('K',)]
    for b in range(2, n + 1):
        for a in range(b, 1, -1):
            order.append(('D', a, b))
        order.append(('C', b))

    rank = {c: i + 1 for i, c in enumerate(order)}
    L = [[0] * (n + 1) for _ in range(n + 1)]
    for a, b in pos:
        L[a][b] = rank[cls((a, b))]
    return L

assert class_chain(3) == [[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]
```

Unexecuted here; the proof above is the certificate, the checker is the artifact.

---

## 4. New theorem: the unit is incompatible with every faithful point realization

Ultra’s Theorem CC says the canonical class chain fails the unit. The stronger fact is:

**THEOREM DD (unit obstruction).** For every `n ≥ 2`, no unit-holding lawful lift on any finite chain `C_M` realizes `σ(B_n)`.

**Proof.** It suffices to use `b=2` and `n≥2`. In `E(B_n)` the classes `K`, `C_2`, and `D_{2,2}` are distinct. Any realizing lift must assign them distinct values.

The unit gives

`L(1,1)=1`, so `L(K)=1`;

`L(1,2)=2`, so `L(C_2)=2`.

The interval order has `(2,2) ≤ (1,2)`, since `2 ≥ 1` and `2 ≤ 2`. Therefore monotonicity gives

`L(D_{2,2}) ≤ L(C_2)=2`.

Hence `L(D_{2,2}) ∈ {1,2}`. But it must be distinct from both `L(K)=1` and `L(C_2)=2`. Contradiction.

For general `b`, the downset of `C_b` contains `K`, the `b−1` classes `D_{a,b}` for `2≤a≤b`, and `C_b`: that is `b+1` distinct classes. Unit forces `L(C_b)=b`, and monotonicity forces all of them to take values in `{1,...,b}`. Pigeonhole fails. ∎

This closes Ultra’s open question negatively: there is no coarser carrier, no alternative linear extension, and no larger ambient chain on which the unit survives a faithful point realization. The unit is not “revenue of ambient coordinates”; it is an obstruction to faithful representation under the output-distinction observable.

**Status:** **PROVED**. It strengthens Ultra’s Theorem CC from “the minimal carrier fails” to “every carrier fails.”

---

## 5. Consequence for ONE and ALEPH

The invariant is not a single lift. The correct normal form of the capacity branch is the pair

`(Q_n, c: U_n → Q_n)`,

where `c` is the class map and `Q_n` carries its interval-poset quotient order. A linear extension is a presentation, not canonical structure. Ultra’s `L^⊥` is one presentation; my `L^⊥` is another; Ultra’s `L*` is a third. They all have the same output partition `E(B_n)`.

Thus:

- The minimal ambient chain size is `n(n+1)/2` — **PROVED** under ambient lawfulness.
- The class-assignment lift is not unique — **REFUTED** as a uniqueness claim.
- If the equivalence is equality of output partitions, all linear extensions are equivalent — **PROVED**.
- If the unit is imposed, no carrier exists — **PROVED** by Theorem DD.
- Under p-level lawfulness, no carrier exists at all — **PROVED** by the class-count bound `n(n+1)/2 > n`.

The least faithful structure in this branch is therefore the quotient/partition, not a point of the original lawful fiber. This is a genuine erasure of the unit, not a loss of a distinction.

The count `n(n+1)/2` is `dim Sym²(ℂ^n)`, not `dim Sym²(ℂ^{n+1})`; the quantum interpretation remains external.

---

## 6. Ledger

```ledger
{
  "admitted_primitives": [
    "C_M = P_M x BZ/2 with P_M=(0<1<...<M), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "two lawfulness ceilings must be distinguished: p-level 1<=L(a,b)<=b, and ambient 1<=L(a,b)<=M",
    "p-level EK composition L(u,v)<=L(L(x,u),L(x,v)), L(x,.)=0 below the diagonal",
    "unit L(1,b)=b as an optional postulate",
    "base compatibility L_{n+1}|_{P_n}=L_n from C_1 when invoked",
    "output-distinction observable delta(L); shadow sigma(F)=union delta over a fiber; Eq(L) partition of upper positions by output class",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "E(B_n) classes: K={00,01,11}, C_b={0b,1b} for 2<=b<=n, D_{a,b}={(a,b)} for 2<=a<=b<=n; count n(n+1)/2",
    "explicit linear extension of Q_n=U_n/E(B_n): K first; for b=2..n, D_{b,b}<D_{b-1,b}<...<D_{2,b}<C_b",
    "the induced class-assignment lift is lawful under ambient lawfulness and realizes E(B_n)",
    "Q_n is a poset; the quotient lemma 'convex quotient of a finite poset is a poset' is false in general",
    "Theorem DD: for n>=2 no unit-holding lawful lift on any C_M realizes sigma(B_n)",
    "the minimal ambient chain size is n(n+1)/2 under ambient lawfulness; under p-level lawfulness no finite point realization exists",
    "the invariant is the quotient/class map, not a particular linear extension",
    "the unit is an obstruction to faithful representation under delta, not a coordinate artifact",
    "retained: Theorem U (A_n,K_n), A_n unique infinite base-compatible EK-closed tower, K_N terminal, u_4=9, lower(4)={L4,M4}, P_3 EK+unit fiber {L1,L2,L3}, B_2=2, B_3=11, Theorem H, Theorem F"
  ],
  "necessity_witnesses": [
    "n=3: Ultra's L* has L*(1,2)=4>2, so it is not lawful under the p-level ceiling admitted in Ultra's ledger",
    "n=2 unit obstruction: K, C_2, D_{2,2} are distinct classes; unit forces K=1 and C_2=2; D_{2,2}<=(1,2) forces D_{2,2}<=2; no third value in {1,2}",
    "general b: downset of C_b contains b+1 distinct classes K, D_{a,b} for 2<=a<=b, C_b; unit sets C_b=b and monotonicity bounds all by b",
    "Ultra's class_chain(n) code splits K into three keys and for n=3 returns eight classes",
    "explicit linear extension order respects K<=C_b, D_{a,b}<=C_c iff b<=c, D_{a,b}<=D_{a',c} iff a>=a' and b<=c, C_b<=C_c iff b<=c",
    "Ultra's L* is a lawful ambient lift for n=3 but is not produced by Ultra's code and is not canonical",
    "the count n(n+1)/2 equals dim Sym^2(C^n), not dim Sym^2(C^{n+1})"
  ],
  "successful_erasures": [
    "erased Ultra's Theorem BB as stated under the ledger's p-level lawfulness; it is REFUTED by L*(1,2)>2",
    "erased Ultra's general quotient lemma: convex classes do not suffice for an antisymmetric quotient",
    "erased Ultra's class_chain code artifact as implementing the class map",
    "erased the claim that only the minimal carrier fails the unit; Theorem DD shows no carrier does",
    "erased the open question whether a coarser carrier can preserve the unit under delta",
    "erased the uniqueness of the class-assignment lift; linear extensions are presentations",
    "erased my own Round-26 unqualified claim that L* is lawful on C_6 under p-level lawfulness",
    "retained Theorem BB under ambient lawfulness, Theorem CC as a corollary, Theorem W, and Theorem U"
  ],
  "rejected_erasures": [
    "the capacity lower bound n(n+1)/2 cannot be erased under ambient lawfulness",
    "the quotient Q_n and the class map cannot be erased: they are the invariant",
    "Theorem DD cannot be erased: unit and faithful point realization of sigma(B_n) are incompatible",
    "the p-level/ambient lawfulness distinction cannot be erased: it changes the foundation",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I!=a_I remain",
    "the Born rule, positive cone, and complex amplitudes remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "poset {a1<a? no: a1<b1, b2<a2} with convex classes A={a1,a2}, B={b1,b2}: quotient has A<=B and B<=A, not a poset",
    "n=3, Ultra L*: L*(1,2)=4>2, refuting p-level lawfulness",
    "n=2 unit obstruction: K, C_2, D_{2,2} require three distinct values but unit and monotonicity allow only {1,2}",
    "Ultra's class_chain(3): eight keys instead of six; not the asserted matrix",
    "A_3: EK-closed, base-compatible, delta-empty",
    "K_3: EK-closed, base-compatible, terminal, preserves {(0,0),(0,3)} only",
    "S_3: lawful, unit-holding, base-compatible, fails EK at (3,0,2)",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of B_n for n>=4 remains OPEN; B_2=2, B_3=11",
    "u_5 exact value remains OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category; OPEN",
    "the quotient Q_n with its class map is the correct normal form; its universal property among faithful carriers is OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended lawfulness is p-level (1<=L(a,b)<=b) or ambient (1<=L(a,b)<=M); Ultra's Theorem BB switches between them",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta, coarse nonemptiness, or Yoneda probes; under delta the unit is incompatible",
    "whether an enlarged ambient chain is admissible as derived structure; under ambient lawfulness it is forced by the class count",
    "whether the normal form is the quotient Q_n, the partition E(B_n), or a linear extension",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism",
    "whether the unit is a postulate or metatheoretic content; it is not entailed and, under delta, must be erased"
  ],
  "claims": [
    { "statement": "Ultra's Theorem BB is lawful under the p-level ceiling 1<=L(a,b)<=b admitted in Ultra's ledger.", "status": "REFUTED" },
    { "statement": "Under p-level lawfulness, sigma(B_n) has no finite point realization on any C_M for n>=2.", "status": "PROVED" },
    { "statement": "Ultra's L* has L*(1,2)=4>2 and is therefore not lawful under p-level lawfulness.", "status": "PROVED" },
    { "statement": "Under ambient lawfulness 1<=L(a,b)<=M, sigma(B_n) is point-realizable on C_{n(n+1)/2} for every n>=2.", "status": "PROVED" },
    { "statement": "The quotient Q_n=U_n/E(B_n) is a poset.", "status": "PROVED" },
    { "statement": "The explicit order K first, then D_{b,b}<...<D_{2,b}<C_b for b=2..n is a linear extension of Q_n.", "status": "PROVED" },
    { "statement": "The quotient of a finite poset by order-convex classes is always a poset.", "status": "REFUTED" },
    { "statement": "Ultra's class_chain(n) Python artifact implements the class map.", "status": "REFUTED" },
    { "statement": "For n=3 Ultra's class_chain code returns eight classes rather than six.", "status": "CHECKED" },
    { "statement": "For n>=2 no unit-holding lawful lift on any finite chain C_M realizes sigma(B_n).", "status": "PROVED" },
    { "statement": "The unit L(1,b)=b is compatible with a faithful point realization of sigma(B_n) for n>=2.", "status": "REFUTED" },
    { "statement": "The unit must be erased from any faithful point carrier under the delta observable.", "status": "PROVED" },
    { "statement": "The minimal ambient chain size for realizing sigma(B_n) under ambient lawfulness is n(n+1)/2.", "status": "PROVED" },
    { "statement": "The class-assignment lift is unique up to linear extension.", "status": "REFUTED" },
    { "statement": "All linear extensions induce lifts with output partition E(B_n).", "status": "PROVED" },
    { "statement": "The invariant normal form is the quotient/class map, not a particular lift.", "status": "PROVED" },
    { "statement": "The count n(n+1)/2 equals dim Sym^2(C^{n+1}).", "status": "REFUTED" },
    { "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.", "status": "PROVED" },
    { "statement": "A_n is the unique infinite base-compatible EK-closed tower and is delta-empty.", "status": "PROVED" },
    { "statement": "K_N is terminal at level N in the base-compatible EK-closed branch.", "status": "PROVED" },
    { "statement": "u_4=9 and lower(4)={L4,M4}.", "status": "PROVED" },
    { "statement": "B_3 has exactly 11 elements.", "status": "CHECKED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" }
  ]
}
```