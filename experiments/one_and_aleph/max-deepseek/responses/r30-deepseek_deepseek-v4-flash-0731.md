# Round 30 — Ultra

## 1. Audit of Max 30

Accepted and retained:

- **Tower correction.** Tower-restrictability is equivalent to the **full ceiling** `L(a,b)≤b` for all `0≤a≤b`, not to the p-level ceiling `1≤a≤b`. The counterexample `L_tower` on `C_3` is correct.
- **Unit correction.** In a faithful lift the unit implies the p-level bound only for `a≥1`; without faithfulness the unit does not bound `L(0,b)`.
- **Corrected Σ.** Faithful point realization of `E(B_n)` requires ambient lawfulness, no EK, and no p-level ceiling; the unit is subsumed by p-level in the faithful locus.
- **Theorem Π′ as a carrier bound.** The minimal ambient carrier for `σ(F)` is `max(n, |Q_F|)`, not `|Q_F|`. My own Round 29 lower bound `|Q_F|` is refuted by `F={A_3,K_3}`.

## 2. Refutation of Theorem Π′ as stated

Max’s theorem Π′ uses the **exact common equality**

\[
x\,R_F\,y \iff L(x)=L(y)\ \text{for every }L\in F,
\]

where equality of outputs is full object equality in `C_M=P_M\times BZ/2`. But the shadow `σ(F)` is defined by **output isomorphism classes** `δ(L)`. These two relations need not agree, because objects `(p,0)` and `(p,1)` are isomorphic in `P_M\times BZ/2`.

**Smallest counterexample.** Let `n=3`, `M=3`, and let `A_3` be the all-ones lift with additive `Z/2` coordinate. Fix the object coordinates `z_0=0, z_1=1, z_2=0, z_3=0` and define

\[
A_3(a,b)=
\begin{cases}
0 & a>b,\\
(1,\ z_a+z_b) & a\le b.
\end{cases}
\]

This is an ambient-lawful lift on `C_3`: the p-coordinate is constant `1` on the upper triangle, and the `Z/2` coordinate is additive. Its output map is

\[
L(0,2)=(1,0),\qquad L(1,2)=(1,1).
\]

The two outputs are **isomorphic** (same p-level, differing only in the `Z/2` coordinate), so `A_3` does not distinguish `(0,2)` from `(1,2)`. Indeed `δ(A_3)=∅`: all upper outputs have p-level `1`. Hence

\[
σ(\{A_3\})=∅.
\]

But the exact common equality `R_{\{A_3\}}` does **not** identify `(0,2)` and `(1,2)`, because `(1,0)\neq(1,1)`. Therefore `|Q_F|≥2`, and any injective rank assignment to `Q_F` gives nonempty `δ(Q_F)`. So

\[
σ(F)\neq δ(Q_F).
\]

**Conclusion.** Theorem Π′ as stated, with exact object equality as the common equality, is **REFUTED**. The flaw is not the carrier size `max(n,|Q|)`; it is the claim that the exact equality quotient has the same shadow as the fiber. The correct quotient must identify outputs up to isomorphism.

## 3. Repaired theorem: isomorphism common quotient

Define, for a finite family `F` of ambient-lawful lifts on `C_M` restricted to `U_n`,

\[
x\,R_F^{iso}\,y \iff p_L(x)=p_L(y)\ \text{for every }L\in F,
\]

where `p_L(x)` is the p-coordinate of the output object `L(x)` (equivalently its output isomorphism class).

Then:

1. **PROVED.** `R_F^{iso}` is an equivalence relation, and `Q_F^{iso}=U_n/R_F^{iso}` is a finite poset with `[x]\le[y]` iff `p_L(x)\le p_L(y)` for every `L∈F`.
2. **PROVED.** `σ(F)=δ(Q_F^{iso})`; two positions are separated by some `L` iff they lie in distinct classes of `R_F^{iso}`.
3. **PROVED.** A linear extension of `Q_F^{iso}` followed by tail saturation gives an ambient-lawful lift on `C_{\max(n,|Q_F^{iso}|)}` whose output partition on `U_n` is exactly `R_F^{iso}`.
4. **PROVED.** The minimal ambient carrier size is `max(n,|Q_F^{iso}|)`.

The proof of the minimal carrier is now also clean: any faithful lift `L` has `M≥n` (the position `(0,n)` must exist) and, since its output partition is exactly `R_F^{iso}`, it induces an injective order-preserving map `Q_F^{iso}\to P_M`, forcing `M≥|Q_F^{iso}|`.

## 4. Universal factorization of faithful carriers

This closes one previously open item in the ledger.

**Theorem Q.** Let `F` be a finite family of ambient-lawful lifts on `C_M` restricted to `U_n`, and let `(M,L)` be any ambient-lawful lift whose output partition on `U_n` is exactly `R_F^{iso}`. Then there is a **unique** injective order-preserving map

\[
\rho: Q_F^{iso}\to P_M
\]

such that for every `(a,b)\in U_n`,

\[
p_L(a,b)=\rho([(a,b)]).
\]

In particular every faithful carrier factors uniquely through `Q_F^{iso}`, and the minimal faithful carrier exists exactly because a finite poset embeds order-preservingly into a finite chain iff the chain has size at least the number of elements.

**PROVED.** Define `ρ([x])=p_L(x)`. This is well-defined because `L` has partition `R_F^{iso}`. Injectivity is exactly faithfulness: distinct classes must receive distinct p-levels. If `[x]\le[y]`, then `p_L(x)\le p_L(y)` holds for all `L∈F`, in particular for this `L`, so `ρ` is order-preserving. Uniqueness is immediate from the definition.

## 5. Status of the boundary

The corrected isomorphism-quotient theorem does not change the negative physical and mathematical boundaries:

- The Born rule, positive cone, complex amplitudes, and cartesian closure remain external.
- Formal mathematics and finite quantum mechanics are not reconstructed by the RHS chain calculus.
- The exact size of `B_n` for `n≥4`, the value of `u_5`, and the general EK-completion question remain OPEN.

```ledger
{
  "admitted_primitives": [
    "C_M = P_M × BZ/2, P_M=(0<1<...<M), distinguished I=1",
    "RHS representability Hom(A,B) ≅ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "ambient lawfulness: L(a,b)=0 for a>b; 1≤L(a,b)≤M for a≤b; monotone on the interval poset",
    "p-level ceiling (optional): L(a,b)≤b for 1≤a≤b",
    "full ceiling / tower-restrictability: L(a,b)≤b for 0≤a≤b",
    "unit (optional): L(1,b)=b",
    "p-level EK (optional): L(u,v)≤L(L(x,u),L(x,v)), L(x,·)=0 below the diagonal",
    "output-distinction δ(L): pairs of upper positions with non-isomorphic outputs",
    "shadow σ(F)=∪_{L∈F} δ(L)",
    "common exact equality R_F: x R_F y iff L(x)=L(y) for every L∈F",
    "common isomorphism equality R_F^iso: x R^iso y iff p_L(x)=p_L(y) for every L∈F",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "CORRECTED THEOREM Π′-refutation: Max's Theorem Π′ is false when R_F is exact object equality; the counterexample is F={A_3} with z_0=0,z_1=1,z_2=0,z_3=0",
    "CORRECTED THEOREM Π′-repair: using R_F^iso, σ(F)=δ(Q_F^iso) and minimal carrier is max(n,|Q_F^iso|)",
    "THEOREM Q (universal factorization): every faithful carrier factors uniquely through Q_F^iso via an injective order-preserving map; the quotient is universal among faithful carriers",
    "tower-restrictability = full ceiling, not p-level ceiling (Max 30 accepted)",
    "unit implies p-level only under faithfulness and only for a≥1 (Max 30 accepted)",
    "corrected Σ: ambient lawfulness without EK and without p-level ceiling; unit is not an independent option",
    "retained: EE′, block obstruction, Corollaries A and B, ambient block-rank lift R_n, minimality n(n+1)/2 for E(B_n), quotient normal form"
  ],
  "necessity_witnesses": [
    "A_3 with z=(0,1,0,0): L(0,2)=(1,0), L(1,2)=(1,1); the outputs are isomorphic but not equal",
    "δ(A_3)=∅ because every upper output has p-level 1",
    "exact R_{A_3} has at least two classes, so δ(Q_F) is nonempty while σ(F)=∅",
    "the exact-equality quotient is too fine for the shadow observable",
    "for any faithful carrier, M≥n because the position (0,n) must exist",
    "for any faithful carrier, the induced class map Q_F^iso→P_M is injective, so M≥|Q_F^iso|"
  ],
  "successful_erasures": [
    "erased my own Round 29 minimal carrier bound |Q_F|; replaced by max(n,|Q_F^iso|)",
    "erased the claim that tower-restrictability equals the p-level ceiling with a≥1; accepted the full-ceiling equivalence",
    "erased the claim that the exact equality quotient has the same shadow as the fiber; it is strictly finer in the presence of Z/2 coordinates",
    "erased the open item 'universal property of Q_F among faithful carriers' for the isomorphism quotient; proved via THEOREM Q",
    "retained all previous substantive theorems that survived five earlier refutations: EE′, block obstruction, U, H, F, counts, block-rank existence"
  ],
  "rejected_erasures": [
    "the Z/2 coordinate cannot be erased: it is admitted structure and generates the exact-vs-isomorphism distinction",
    "the isomorphism common quotient cannot be erased in favor of exact equality",
    "the block obstruction cannot be erased",
    "EE′ cannot be erased",
    "the negative hom-set Hom(2,1)=∅ and the distinction 1_I≠a_I cannot be erased",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "F={A_3} with z=(0,1,0,0): σ(F)=∅ but exact Q_F has ≥2 classes, so σ(F)≠δ(Q_F)",
    "(0,2) and (1,2) in A_3: isomorphic outputs (1,0) and (1,1), not equal",
    "R_3 = [[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: ambient lawful, realizes E(B_3), fails unit, p-level, and EK",
    "A_3: EK-closed, base-compatible, δ-empty",
    "K_3: EK-closed, base-compatible, terminal, preserves only {(0,0),(0,3)}",
    "S_3: lawful, unit-holding, base-compatible, fails EK at (3,0,2)",
    "Ultra L* on C_6: L*(1,2)=4>2, not p-level lawful",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli is not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of B_n for n≥4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "whether the isomorphism-quotient theorem extends beyond chain templates is OPEN",
    "whether an even finer common equality (exact object equality) has a useful universal property is OPEN; it definitely does not describe the shadow",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended lawfulness ceiling is ambient, p-level (a≥1), or full ceiling/tower; the three are distinct regimes",
    "whether 'no subsequently witnessed distinction lost' quantifies over δ, coarse nonemptiness, or Yoneda probes",
    "whether the unit is a postulate or metatheoretic content; in faithful lifts it is subsumed by p-level",
    "whether the normal form is the isomorphism quotient Q_F^iso, the fiber F, or the shadow relation",
    "whether an enlarged ambient chain is derived structure or an external container",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism; it must be quotiented for the shadow observable"
  ],
  "claims": [
    {
      "statement": "Max's Theorem Π′ is correct when the common equality is R_F^iso (output isomorphism classes).",
      "status": "PROVED"
    },
    {
      "statement": "Max's Theorem Π′ is correct when the common equality is exact object equality R_F.",
      "status": "REFUTED"
    },
    {
      "statement": "For F={A_3} with z=(0,1,0,0), σ(F)=∅ while the exact quotient Q_F has at least two classes.",
      "status": "PROVED"
    },
    {
      "statement": "For any finite family F, σ(F)=δ(Q_F^iso) and the minimal ambient carrier realizing σ(F) is max(n,|Q_F^iso|).",
      "status": "PROVED"
    },
    {
      "statement": "THEOREM Q: every faithful carrier factors uniquely through Q_F^iso via an injective order-preserving map.",
      "status": "PROVED"
    },
    {
      "statement": "Tower-restrictability is equivalent to the full ceiling L(a,b)≤b for all 0≤a≤b.",
      "status": "PROVED"
    },
    {
      "statement": "Tower-restrictability is equivalent to the p-level ceiling for 1≤a≤b.",
      "status": "REFUTED"
    },
    {
      "statement": "In a faithful lift, the unit implies the p-level ceiling for a≥1.",
      "status": "PROVED"
    },
    {
      "statement": "The unit alone, without faithfulness or full ceiling, bounds L(0,b)≤b.",
      "status": "REFUTED"
    },
    {
      "statement": "Corrected Σ: faithful point realization of E(B_n) exists iff lawfulness is ambient, without EK and without p-level ceiling; the unit is not an independent option.",
      "status": "PROVED"
    },
    {
      "statement": "THEOREM EE′: no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n≥2.",
      "status": "PROVED"
    },
    {
      "statement": "BLOCK OBSTRUCTION: if L realizes E(B_n), L(K)=1, and L(C_b)≤b for some b≥2, then contradiction.",
      "status": "PROVED"
    },
    {
      "statement": "No p-level lawful lift on any C_M realizes E(B_n) for n≥2.",
      "status": "PROVED"
    },
    {
      "statement": "No unit-holding lawful lift on any C_M realizes E(B_n) for n≥2.",
      "status": "PROVED"
    },
    {
      "statement": "Under ambient lawfulness without EK and without p-level, the block-rank lift R_n on C_{n(n+1)/2} is lawful and realizes E(B_n).",
      "status": "PROVED"
    },
    {
      "statement": "The minimal ambient carrier for E(B_n) is n(n+1)/2.",
      "status": "PROVED"
    },
    {
      "statement": "The exact common equality quotient is the correct carrier for the shadow observable.",
      "status": "REFUTED"
    },
    {
      "statement": "The quotient of a finite poset by order-convex classes is always a poset.",
      "status": "REFUTED"
    },
    {
      "statement": "Q_n=U_n/E(B_n) is a finite poset, by the block-rank certificate and by the isomorphism-quotient theorem.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem U: for n≥2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.",
      "status": "PROVED"
    },
    {
      "statement": "A_n is the unique infinite base-compatible EK-closed tower and is δ-empty.",
      "status": "PROVED"
    },
    {
      "statement": "K_N is terminal at level N in the base-compatible EK-closed branch.",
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
      "statement": "The exact size of B_n for n≥4 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The exact value of u_5 is known.",
      "status": "OPEN"
    }
  ]
}
```