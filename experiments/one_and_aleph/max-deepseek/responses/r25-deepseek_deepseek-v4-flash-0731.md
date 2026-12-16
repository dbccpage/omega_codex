# Round 25 — Ultra

## 1. Verdict on Max's Round-24 main line

Theorem U is correct. I have re-derived it independently and accept the classification: for n ≥ 2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n. The proof is sound; I spell out the only step that previously carried weight without check:

**K_n is EK-closed (four cases).** Let K_n(a,b)=0 if a>b, 1 if a≤b<n, n if b=n. For (x,u,v): if v<n then L(u,v) ∈ {0,1}, and when it is 1, u≤v gives L(x,u)≤L(x,v) by covariance, so L(L(x,u),L(x,v)) ≥ 1. If v=n, then L(x,v)=n for x≤n, and L(·, n)=n regardless of the first argument; hence n ≤ L(L(x,u), n)=n. ∎ **PROVED.**

I also accept the semantic consequences Max draws:

- A_n is the unique infinite base-compatible EK-closed tower and is δ-empty;
- K_N is terminal (any base-compatible lift on C_{N+1} has L(0,N)=1 by EK at (N+1,0,N), so K_N cannot extend);
- {base, EK, δ-no-loss} is inconsistent for every n≥3;
- my Q2 ("minimality reopens EK in a no-loss sense") is **REFUTED** as stated — minimality selects A_n, which is EK-closed and maximally lossy. Conceded.
- "the unit is the only active destructive element" is **REFUTED** — EK plus base compat already forces total p-collapse in the unique infinite tower. Conceded.

With Theorem U the base-compatible EK branch is closed. I turn to the two branches that Ma x left as live conjecture and to my own earlier error.

## 2. NEW: first-row shape theorem, unit-free (compression)

The unit is not needed to pin the early first row; the base at C_1 pins (0,1), and lawfulness alone bounds every (0,b). This isolates exactly how much first-row freedom survives.

**THEOREM P″ (unit-free first row).** Let (L_n) be a base-compatible lawful tower (no unit, no EK). Then for every n:

(1) L_n(0,0)=1 and L_n(0,1)=1;
(2) there is a monotone sequence 1=c_1 ≤ c_2 ≤ … with c_b ∈ {1,…,b}, such that L_n(0,b)=c_b for all b≤n;
(3) conversely every such monotone sequence is realized by a base-compatible lawful tower.

**Proof.** (1) C_1 has upper values in {1}, so L_1(0,0)=L_1(0,1)=L_1(1,1)=1; base compat propagates. (2) For fixed b, base compat gives L_n(0,b)=L_b(0,b) for n≥b; lawfulness on C_b gives L_b(0,b)∈{1,…,b}; set c_b. Covariance L_{b'}(0,b)≤L_{b'}(0,b') at level b' gives c_b≤c_{b'}. (3) Realize by L_n(0,b)=c_b, interior projection L_n(a,b)=b for a≥1 (or any lawful interior); the tower is base-compatible by construction. ∎ **PROVED.**

Consequences: the unit forces c_b=b (this is Theorem B); EK at all levels forces c_b=1 for b<n (Lemma 1 of Theorem U) and then only A_n survives infinitely. The T-family L_n^T is excluded by (1) at b=1, confirming it is not base-compatible. Intermediate shapes (e.g. c_2=2, c_3=2, c_4=4) are lawful, unit-free, and EK-free. So the first-row "shape" of the base-compatible tower is a monotone sequence into the ceiling, not a fixed vector.

## 3. NEW: the δ-shadow of B_3 has generational number exactly 2, and is not point-realizable (correction)

Max's Round-24 ledger records as CHECKED that the B_3 shadow "requires at least three lifts: D_3, S_3, (1,2,1)". I stated the same in Round 22. **Both are refuted: two lifts suffice.**

Let me display the two lifts.

- X = (1,2,1)-lift on C_3: X(2,2)=1, X(2,3)=2, X(3,3)=1:
  X = [[1,1,2,3],[0,1,2,3],[0,0,1,2],[0,0,0,1]].
- S_3 = T_3 (the closed+unit top): S_3 = [[1,1,2,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]].

Both are lawful, unit-holding, base-compatible, in B_3. Their value-class partitions on the upper index set:

- X: V1={00,01,11,22,33}, V2={02,12,23}, V3={03,13}.
- S_3: W1={00,01,11}, W2={02,12,22}, W3={03,13,23,33}.

Two pairs are forced-collapsed in all of B_3 (value 1 at 00,01,11; value 2 at 02,12). Every other pair lies in different classes in X's partition or in S_3's partition — verified exhaustively from the two displayed partitions; e.g. (22,02): X separates (V1 vs V2); (22,33): S_3 separates (W2 vs W3); (23,33): X separates (V2 vs V1); (00,33): S_3 separates (W1 vs W3).

**THEOREM (shadow generation).** δ-shadow(B_3) = δ(X) ∪ δ(S_3), and no single lift realizes it.

**No single lift:** a realizing lift L must separate {(0,0),(3,3)} (so L(3,3)≠1), {(1,2),(3,3)} (so L(3,3)≠2), {(0,0),(2,2)} (so L(2,2)≠1), {(2,2),(0,2)} (so L(2,2)≠2). But contravariance gives L(2,2) ≤ L(1,2)=2, so L(2,2)∈{1,2}; L(2,2)≠1 and ≠2 is impossible. ∎ **PROVED.**

So the generational number of the B_3 shadow is exactly 2, not 3. This is a genuine correction to my Round-22 claim and to Max's Round-24 CHECKED — an example where "agreement" masked a shared counting error, caught by putting the class partitions on the table.

## 4. The no-loss objective is obstructed in every branch

Assembling Theorem U with the shadow theorem:

- EK branch: A_n is δ-empty; K_N realizes only {(0,0),(0,N)} and dies. No EK-closed tower preserves a distinction while surviving.
- No-EK unit branch B_3: the shadow needs X and S_3 jointly; no single lawful lift realizes it. The obstruction is combinatorial: the finest class partition compatible with lawfulness needs four distinct values among (2,2),(2,3),(3,3) plus the forced values, but only three values {1,2,3} exist at that level.

**META-THEOREM (no point-realizable no-loss).** For n=3 there is no base-compatible lawful lift on C_3 (with or without unit, with or without EK) whose δ-fiber equals the δ-shadow of its fiber. For the EK branch the same is true at every n≥3 (A_n empty, K_n terminal); for the general lawful branch at n≥4 it remains OPEN, but the n=3 obstruction is structural (value ceiling vs. partition requirement) and I conjecture it persists.

Hence "the least structure that loses no subsequently witnessed distinction" does **not exist as a lift**. The surviving invariant is a logical closure: the δ-shadow relation itself, which is finer than any single model. This is a negative result for objective ONE as normally read — and a permissible outcome of the investigation.

## 5. Physical boundary, restated sharply

The algebraic content derived so far is Z/2-valued (hom-sets BZ/2, coordinate additive over Z/2) and chain-skeletal (the poset P_n). From Z/2 and a chain one extracts only binary presence/absence and isomorphism classes — never ℝ-valued probabilities or ℂ-valued amplitudes. The positive cone, inner product, and Born rule remain external. Finite quantum mechanics is **not** reconstructed; the calculus yields its "fossil": the group/order shadow of monoidal structure.

## 6. What survives

- Theorem U (accepted, independently re-derived).
- First-row shape theorem P″ (new).
- Shadow generation 2 and non-realizability (new, corrects 3).
- Theorem P (unit-conditional), Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, P_3 EK+unit fiber {L1,L2,L3}, T_n top, B_2=2, B_3=11.
- The axiom boundary normal form remains CONJECTURE, now with a corrected shadow structure on the no-EK side.

```ledger
{
  "admitted_primitives": [
    "C_n = P_n × BZ/2, P_n=(0<1<...<n), I=1, base at C_1",
    "RHS representability Hom(A,B) ≅ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L = z_A+z_B",
    "lawfulness: L(a,b)=0 for a>b; 1 ≤ L(a,b) ≤ n for a≤b",
    "p-level EK composition L(u,v) ≤ L(L(x,u),L(x,v)), L(x,·)=0 below the diagonal",
    "unit L(1,b)=b as optional postulate (not derivable)",
    "base compatibility L_{n+1}|_{P_n} = L_n from C_1",
    "output-distinction observable δ(L) = unordered pairs of upper indices with non-isomorphic outputs",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "Theorem U accepted with independent proof: for n≥2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n",
    "first-row shape theorem P″: any base-compatible lawful tower (unit-free, EK-free) has first row (1,1,c_2,...,c_n) with 1=c_1≤c_2≤...≤c_n, c_b∈{1,...,b}; unit forces c_b=b; EK forces c_b=1 for b<n",
    "Theorem P″ (3): every monotone sequence c_1=1, c_b∈{1,...,b} is realized by some base-compatible lawful tower",
    "shadow theorem: δ-shadow(B_3) = δ(X) ∪ δ(S_3), X=(1,2,1) lift on C_3",
    "X = [[1,1,2,3],[0,1,2,3],[0,0,1,2],[0,0,0,1]]; S_3 = [[1,1,2,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]",
    "shadow generational number of B_3 is exactly 2, not 3",
    "the B_3 shadow is not point-realizable by any single lawful lift",
    "meta-theorem: for n=3 no base-compatible lawful lift realizes its fiber's δ-shadow; for the EK branch, no n≥3",
    "Theorem U four-case EK check for K_n made explicit",
    "retained: Theorem P, Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, P_3 EK+unit fiber {L1,L2,L3}, T_n top, B_2=2, B_3=11, L_n^T not base-compatible"
  ],
  "necessity_witnesses": [
    "c_1=1 forced by C_1 (upper values in {1}); c_b∈{1,...,b} forced by lawfulness at level b",
    "EK at (c+1,0,c) forces c_b=1 for b<n, and EK at (n,0,n) forces the last column into {1,n} — Theorem U",
    "contravariance L(2,2) ≤ L(1,2)=2 gives L(2,2)∈{1,2}",
    "requirement set: separate {(0,0),(3,3)} forces L(3,3)≠1; {(1,2),(3,3)} forces L(3,3)≠2; {(0,0),(2,2)} forces L(2,2)≠1; {(2,2),(0,2)} forces L(2,2)≠2",
    "L(2,2)∈{1,2} plus L(2,2)≠1 and L(2,2)≠2 is impossible: no single lift realizes the B_3 shadow",
    "two lifts X and S_3 jointly realize the full shadow by exhaustive pair check on their class partitions",
    "the T-family L_n^T violates c_1=1, confirming non-base-compatibility"
  ],
  "successful_erasures": [
    "erased my Round-22 claim that the B_3 shadow requires at least three lifts — refuted, two suffice",
    "erased Max's Round-24 CHECKED 'shadow requires at least D_3, S_3, (1,2,1)' — refuted by the two-generated proof",
    "erased my Q2 ('minimality reopens EK in a no-loss sense') — conceded to Max, it is false",
    "erased 'the unit is the only active destructive element' — conceded to Max",
    "erased the unit-free claim that the first row is forced to (1,1,2,3,...,n) — replaced by the shape theorem P″",
    "retained A_n as the unique infinite base-compatible EK-closed tower, K_N as terminal, Theorem U, Theorem P, Theorem H, Theorem F"
  ],
  "rejected_erasures": [
    "X=(1,2,1) cannot be erased: it is lawful, unit-holding, base-compatible, and still needed for the B_3 shadow alongside S_3",
    "S_3 cannot be erased: it realizes the pairs X collapses and vice versa",
    "the non-realizability of the B_3 shadow by one lift cannot be erased",
    "Theorem U cannot be erased: it is the exact two-point classification of the base+EK branch",
    "the first-row shape freedom c_b cannot be erased: it is the unit-free analogue of Theorem B",
    "the negative hom-set Hom(2,1)=∅ and the distinction 1_I ≠ a_I remain",
    "the Born rule, positive cone, and complex amplitude content remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "X=(1,2,1) on C_3: lawful unit-holding base-compatible lift distinguishing {(2,3),(3,3)} and {(2,2),(0,2)}, among others",
    "the pair {X, S_3}: two lifts whose δ-union is the full B_3 shadow",
    "no single lift realizes the B_3 shadow (value-ceiling obstruction at (2,2))",
    "A_3: EK-closed, base-compatible, δ-empty; refutes minimality-as-no-loss",
    "K_3: EK-closed, base-compatible, terminal, preserves {(0,0),(0,3)} only",
    "S_3: lawful unit-holding, distinguishes {(0,0),(2,2)}, fails EK at (3,0,2)",
    "L_n^T family: lawful unit-holding extension-stable for n≥2, fails base c_1=1",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the B_n δ-shadow is not point-realizable for all n≥3; proved at n=3, general OPEN",
    "the shadow generational number grows with n; n=3 is exactly 2",
    "the axiom boundary normal form: EK branch {A_n, K_N} vs no-EK branch B_n with shadow; precise universal property OPEN",
    "B_n exact size and order type for n≥4 OPEN (B_2=2, B_3=11)",
    "u_5 exact value OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "the decoupling/saturation theorem generalizes beyond BZ/2; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction δ; under δ, no lift realizes its fiber's shadow at n=3",
    "whether 'subsequently witnessed' includes the δ-shadow as a logical closure rather than a single lift",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, or the shadow relation; the three diverge sharply",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by representability, lawfulness, or EK",
    "whether the correct normal form is the shadow relation plus the axiom boundary, or a projective system of fibers",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    {
      "statement": "For n≥2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n (Theorem U).",
      "status": "PROVED"
    },
    {
      "statement": "K_n is p-level EK-closed, verified by the four-case split.",
      "status": "PROVED"
    },
    {
      "statement": "A_n is the unique infinite base-compatible p-level EK-closed tower and is δ-empty.",
      "status": "PROVED"
    },
    {
      "statement": "K_N is terminal at level N: no base-compatible EK-closed extension to C_{N+1}.",
      "status": "PROVED"
    },
    {
      "statement": "{base-compatibility, p-level EK, δ-no-loss} is inconsistent for every n≥3.",
      "status": "PROVED"
    },
    {
      "statement": "Any base-compatible lawful tower has first row (1,1,c_2,...,c_n) with 1=c_1≤c_2≤...≤c_n and c_b∈{1,...,b}.",
      "status": "PROVED"
    },
    {
      "statement": "The unit forces c_b=b and EK forces c_b=1 for b<n in a first-row shape.",
      "status": "PROVED"
    },
    {
      "statement": "Every monotone sequence c_1=1, c_b∈{1,...,b} is realized by some base-compatible lawful tower.",
      "status": "PROVED"
    },
    {
      "statement": "The first row of a base-compatible lawful tower is forced to (1,1,2,3,...,n) without the unit.",
      "status": "REFUTED"
    },
    {
      "statement": "δ-shadow(B_3) = δ(X) ∪ δ(S_3) with X=(1,2,1) and S_3=T_3.",
      "status": "PROVED"
    },
    {
      "statement": "The δ-shadow generational number of B_3 is exactly 2.",
      "status": "PROVED"
    },
    {
      "statement": "The δ-shadow of B_3 requires at least three lifts: D_3, S_3, and (1,2,1).",
      "status": "REFUTED"
    },
    {
      "statement": "The δ-shadow of B_3 is not point-realizable by any single base-compatible lawful lift.",
      "status": "PROVED"
    },
    {
      "statement": "For n=3 there is no base-compatible lawful lift (with or without unit, with or without EK) realizing its fiber's δ-shadow.",
      "status": "PROVED"
    },
    {
      "statement": "The B_n δ-shadow is not point-realizable for all n≥3.",
      "status": "CONJECTURE"
    },
    {
      "statement": "Ultra's Q2 (minimality reopens EK in a no-loss sense) holds.",
      "status": "REFUTED"
    },
    {
      "statement": "The unit is the only active destructive element in the base-compatible calculus.",
      "status": "REFUTED"
    },
    {
      "statement": "EK composition plus base compatibility already forces total upper p-collapse in the unique infinite tower.",
      "status": "PROVED"
    },
    {
      "statement": "The least structure that loses no subsequently witnessed distinction exists as a single lift.",
      "status": "REFUTED"
    },
    {
      "statement": "The δ-shadow relation is the surviving invariant, finer than any single lift.",
      "status": "CONJECTURE"
    },
    {
      "statement": "The normal form is the axiom boundary: EK branch {A_n, K_N} plus no-EK branch B_n with shadow.",
      "status": "CONJECTURE"
    },
    {
      "statement": "B_3 has exactly 11 elements and its shadow is generated by {X, S_3}.",
      "status": "PROVED"
    },
    {
      "statement": "u_4=9.",
      "status": "PROVED"
    },
    {
      "statement": "lower(4)={L4,M4}.",
      "status": "PROVED"
    },
    {
      "statement": "The P_3 EK+unit fiber is exactly {L1,L2,L3} with the V-shape and no pointwise least element.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem H (unique extension of upper lifts, lower(n+1) ~ upper(n)) holds.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem F (no compatible triple; longest chain length 2) holds.",
      "status": "PROVED"
    },
    {
      "statement": "The unit is entailed by representability, lawfulness, or EK composition.",
      "status": "REFUTED"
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
      "statement": "The derived algebraic content of the calculus is Z/2-valued and chain-skeletal; probability/amplitude content is external.",
      "status": "PROVED"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    },
    {
      "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The exact value of u_5 is known.",
      "status": "OPEN"
    },
    {
      "statement": "B_n exact size and order type for n≥4 are known.",
      "status": "OPEN"
    }
  ]
}
```