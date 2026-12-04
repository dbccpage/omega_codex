# Relative holonomy bridge (second slice of the three-principles study)

Module: `fm/lean/Math/WitnessedDifference/RelativeHolonomyBridge.lean`, DAG node DER-195.
Receipt: `dag/derivations/integration/evidence/lean_receipts/wdp_relative_holonomy_bridge_verification.json` (43 theorems; axioms used
are `propext` and `Quot.sound` only).
Finite check: `code/rust/checks/checks_g05/src/bin/check_relative_holonomy_bridge.rs`, label FINITE_COMPUTATION.

This is the second slice of the study "Three action principles, one witness?"
(2026-11-11). The first slice, `RelativePhaseWitness` (DER-173), states cost bounds and
intensities for two phase triples and constructs no common space. Two adversarial reviews
of that slice named the missing construction as the next target. This module supplies it
for three parallel edges with phases in sixths of a turn.

The common space is the relative holonomy `relHol6`: the differences of the second and
third phase to the first, modulo a whole turn. The minimum repair cost and the intensity
are both functions of it. The intensity is not a function of the minimum cost. At order 6
the minimum cost is a function of the intensity, and the cost loses exactly the
distinction between the intensities 3 and 4.

Nothing here is about a physical system, a continuum equation or an experiment, and the
quotient cost is not called an action. The module says nothing about variety.

## Statements

The lift-by-lift reading of DER-173.

1. `fixed_lift_minima_differ`: with the first phase lifted by one turn the labels of the
   triples `(0, 0, 2)` and `(0, 1, 2)` are `(6, 0, 2)` and `(6, 1, 2)`. Every repair of
   the first costs at least 6 and 6 is attained; every repair of the second costs at
   least 5 and 5 is attained. In DER-173 this was a finite check.

Minimum repair cost for every order `N`. Lifts add integer multiples of `N`.

2. `mul_trichotomy`: a multiple of a positive `N` is 0, or at least `N`, or at most `-N`.
3. `gapCostN_lower`: for `N > 0` and all integers `d1`, `d2`, every repair of every lift
   of the phases `(0, d1, d2)` costs at least `gapCostN N d1 d2`, which is `N` minus
   `largestGap N d1 d2`. No range is assumed for `d1`, `d2`.
4. `gapCostN_attained`: for `0 ≤ d1, d2 < N` that value is attained by some lift and
   repair. All four range bounds are needed.
5. `cost_shift`: a common shift of the phases and whole multiples of `N` in the two
   differences move into the repair and the lifts.
6. `min_cost_is_gapCostN`: for every `N > 0` and every integer phase triple, the minimum
   over all lifts and repairs exists and equals `gapCostN N ((k2 - k1) % N) ((k3 - k1) % N)`.

The common space at order 6.

7. `relHol6_cast`: the components of `relHol6 k` are `(k2 - k1) % 6` and `(k3 - k1) % 6`.
8. `relHol6_is_cycle_holonomy_mod_six`: they are the holonomies (existing `hol`) of the
   2-cycles formed by edge 2 against edge 1 and by edge 3 against edge 1, modulo 6.
9. `relHol6_image`: every class `h` of the carrier `RelativeHolonomy6 = Fin 6 × Fin 6`
   is `relHol6 (0, h.1, h.2)`. With the bound in the type, the image of `relHol6` is
   exactly the 36 pairs with both entries below 6.
10. `relHol6_eq_iff`: two triples have the same relative holonomy exactly when they differ
    by one common shift of the three phases and whole turns on single edges.
11. `min_cost_is_hCost_of_relHol6`: the minimum repair cost of a triple, over every
    whole-turn lift and every repair, is `hCost (relHol6 k)`.
12. `min_cost_factors_through_relHol6`: one function on the image of `relHol6` returns,
    for every triple, a lower bound of every lift and repair that is attained.
13. `intensity_is_hIntensity_of_relHol6`: the intensity of a triple is
    `hIntensity (relHol6 k)`. Proof: the triple and the class representative shifted by
    `k1 mod 6` agree modulo 6, and a common shift does not change the intensity (30).
14. `intensity_factors_through_relHol6`: `FactorsOnImage relHol6 intensity3`.
15. `intensity_does_not_factor_through_min_cost`:
    `¬ FactorsOnImage (fun k => hCost (relHol6 k)) intensity3`. Data: `(0, 0, 2)` and
    `(0, 1, 2)`, cost 2 both, intensities 3 and 4.
16. `hIntensity_does_not_factor_through_hCost`: the same on the classes,
    `¬ FactorsOnImage hCost hIntensity`. Data: the classes `(0, 2)` and `(1, 2)`.
17. `cost_intensity_table_order6`: every triple lies in one row of the table below.
18. `min_cost_factors_through_intensity_order6`:
    `FactorsOnImage intensity3 (fun k => hCost (relHol6 k))`.

| minimum cost | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| intensity | 9 | 7 | 3 or 4 | 1 | 0 |
| classes (finite check) | 1 | 6 | 6 and 6 | 15 | 2 |

Readouts of Gaussian-integer pairs.

19. `three_readouts_decode_relative_phase_exact`: a decoder from `(weights, mix, quad)` to
    `(relCos, relSin)` exists. It halves an even integer. In DER-173 the decoder returned
    twice each component.
20. `relative_data_norm`: `relCos^2 + relSin^2 = w1 * w2`.
21. `readout_coherence`: `(mix - w1 - w2)^2 + (w1 + w2 - quad)^2 = 4 * w1 * w2`.
22. `readout_tuple_refused`: no pair has weights `(1, 1)`, `mix = 2`, `quad = 3`.

Support (theorems of the module that the statements above use).

23. `sixthRoot_mod`, 24. `intensity3_residues`, 25. `relHol6_residues`: the root table,
    the intensity and `relHol6` depend on the phases modulo 6.
26. `intensity_on_residues`: statement 13 on all 216 residue triples, a corollary of 13.
    Before the review of 2026-11-11 it was proved by evaluating the 216 cases and 13 was
    derived from it; the dependency now runs the other way.
27. `cost_intensity_table_on_classes`: statement 17 on the 36 classes, by evaluation.

The typed carrier (added after the review of 2026-11-11).

28. `gapCostN_nonneg`: for `0 ≤ d1, d2 < N`, `0 ≤ gapCostN N d1 d2`, because the value is
    attained (4) by a sum of absolute values. Outside that range it can be negative:
    `gapCostN 6 7 7 = -1`, while the class of `(7, 7)` is `(1, 1)` with cost 1.
29. `hCost_nonneg`: `0 ≤ hCost h` for every class `h`. `hCost` and `hIntensity` take
    `RelativeHolonomy6 = Fin 6 × Fin 6`, so no pair outside the 36 classes can be passed
    to them. A pair of naturals enters only with a proof of both bounds. A numeral at
    `Fin 6` is read modulo 6 by Lean's `OfNat` instance, so the literal `((7 : Fin 6), 7)`
    names the class `(1, 1)` and not an inadmissible pair.

Phase-shift invariance of the intensity (added after the review of 2026-11-11).

30. `intensity3_shift`: `I(k1 + s, k2 + s, k3 + s) = I(k1, k2, k3)` for every triple and
    every shift. The shifted sum is `sixthRoot s` times the sum, and that factor has norm
    1. It uses:
31. `eNorm_mul`: `N(z w) = N(z) N(w)` for Eisenstein integers;
32. `eMul_assoc`, 33. `eMul_eAdd`: associativity and distributivity of the product;
34. `sixthRoot_succ`, 35. `sixthRoot_add`: `sixthRoot (k + s) = sixthRoot s * sixthRoot k`
    for every `k` and `s`, by induction on `s` from the step `k ↦ k + 1` of
    `RelativePhaseWitness.sixthRoot_table`;
36. `sixthRoot_norm`: every sixth root has norm 1 (the six entries of the same table);
37. `eNorm_unit_mul`: multiplication by an element of norm 1 keeps the norm.

Order 24 (added after the review of #49).

38. `root24_order`: in the chosen carrier `Z[x]/(x^8 - x^4 + 1)` (`Cyc24`, coefficients of
    `1, x, ..., x^7`, with `x^8 = x^4 - 1`) the class of `x` has order exactly 24.
39. `intensity24_order6`: `intensity24 k`, the element `∑_{i,j} x^(k_i - k_j)`, is on the
    representatives `(0, 4 d1, 4 d2)` the integer `hIntensity (d1, d2)`. So the order 24
    carrier computes the order 6 intensity on all 36 classes.
40. `intensity24_pair`: `(0, 0, 8)` and `(0, 3, 9)` have intensity 3 both.
41. `minCost24_is_min`: `minCost24` is the minimum over all lifts by multiples of 24 and
    all repairs (an instance of 6).
42. `minCost24_pair`: their minimum costs are 8 and 9.
43. `min_cost_does_not_factor_through_intensity_order24`:
    `¬ FactorsOnImage intensity24 minCost24`.

So at order 6 the minimum cost is a function of the intensity (18), and at order 24 it is
not (43). With 15, neither functional determines the other in general. That
`x^8 - x^4 + 1` is the 24th cyclotomic polynomial is a chosen carrier, not proved here;
38 shows only that `x` has order 24 in it, and 39 that the carrier agrees with the
Eisenstein carrier at order 6.

The only finite evaluations left in the module are the six norms and the six steps of the
root table (in DER-173), the two data comparisons of 15 and 16, and the 36-class table
27. The argument for 30 uses the roots only through "unit norm" and "adding indices
multiplies roots"; it is written for sixth roots because the carrier is the Eisenstein
integers.

## What the statements say together

- Both functionals factor through the relative holonomy (12 and 14). The projection to
  `relHol6` discards one common shift of the three phases and whole turns on single
  edges, and nothing else (10). It keeps everything the minimum cost and the intensity
  depend on.
- The scalar cost keeps less than the intensity. No decoder recovers the intensity from
  the minimum cost (15, 16). By the table (17) the loss at order 6 is one distinction:
  cost 2 carries intensity 3 or 4, and every other cost value carries one intensity.
- At order 6 the loss is one-way: the cost is a function of the intensity (18). This is
  a fact about order 6 and not a law. The finite check finds the same at every order
  below 24, and at order 24 the classes `(0, 8)` and `(3, 9)` have equal intensity 3 and
  costs 8 and 9. In general neither functional determines the other.
- The cost side holds for every order (6). The intensity side is stated at order 6 only,
  because the carrier is the Eisenstein integers.
- For two alternatives, the three readouts and `(weights, relCos, relSin)` determine each
  other (19, with the two laws of DER-173). The coherence identity (21) is a necessary
  condition on a tuple of readouts. It is not sufficient: `(3, 3, 12, 6)` satisfies it and
  3 is not a norm of a Gaussian integer (finite check).

## Task, comparison class, cost measure

Task: minimise the sum of the absolute residuals of three parallel edges over the admitted
repairs and lifts. The residuals all reach zero only when the three phases are equal
modulo `N`; otherwise the minimum is positive. Comparison class: every integer potential
difference and every lift of each phase by an integer multiple of `N` (`N = 6` in the
order 6 statements). Cost measure: the unweighted sum of absolute residuals.

## Admissions

- `S0_lean_core_host`: Lean 4.33 core as host logic.
- `S5_additive_cost_target`: the cost is the additive sum of absolute residuals.
- Chosen carriers and readouts: those of DER-173.
- Chosen representative of a class: `(0, d1, d2)`.
- Supplied data: the triples `(0, 0, 2)`, `(0, 1, 2)`; the lifted labels `(6, 0, 2)`,
  `(6, 1, 2)`; the tuple `(1, 1, 2, 3)`.
- Imported reading: amplitudes of alternatives add and a readout is a squared modulus
  (as in DER-173). It is not a hypothesis of any theorem.

## Differences from the proposal

The slice was proposed with 23 trial statements. The module differs in these points.

- The gap formula is stated on the classes, for points `0, d1, d2` in any order
  (`gapCostN N d1 d2`), and for every integer phase triple (statement 6). The proposal
  stated it for three residues listed in increasing order. The sorted statement is the
  special case `d1 = r2 - r1`, `d2 = r3 - r1`.
- The lower bound (3) carries no range hypotheses. The trial statement carried four, and
  none was needed.
- The order 6 lemmas `gapCost_lower`, `gapCost_attained` of the proposal are instances of
  3 and 4 and are not separate statements.
- Added: 8 (the tie to the existing `hol`), 9 (the image), 10 (the fibres), 12 (the cost
  as one function on the image) and 17 (the table). They were not in the proposal. 17
  replaces the trial lemma `hCost_of_hIntensity_on_classes`.
- The cost and the intensity are `Int` valued, as `threeEdgeCost` and `intensity3` are.

## Not shown

- The intensity factorisation statements at orders other than 6.
- The comparison of cost and intensity at every order (finite check for orders 1..24;
  Lean at order 6 and for one pair at order 24).
- A map between Gaussian-integer pairs and integer claims on two paths.
- That rational or real potentials do no better than integer potentials.
- The converse of the coherence identity (it is false; see above).
- Graphs other than three parallel edges.
- Anything about a continuum equation, a quantum potential, a variational principle, an
  experiment, or the relational variety.

## Reproduce

```
lake build WitnessedDifference.RelativeHolonomyBridge
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.RelativeHolonomyBridge --verify-receipt
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g05 --bin check_relative_holonomy_bridge --
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_check_relative_holonomy_bridge
OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_relative_holonomy_bridge_mutations
```

The mutation test compiles the unmutated source first, then 44 false variants; each
variant must fail to compile. Nine were added after the review of 2026-11-11: positive
cost on every class, nonnegativity on untyped pairs (false at `(7, 7)`), nonnegativity
without the upper or without the lower bound, an additive norm, a shift by one sixth too
many, root norm 2, norm preservation without the unit hypothesis, and a shift on two
paths only. Its docstring lists five variants that are absent because
the changed statement is still true.

A failed compile alone does not say why the mutant failed. For 24 of the 44 mutants the
test also shows that the mutated statement elaborates and is false: it appends to the
mutant an `example : False` that applies the mutated theorem to a named counterexample
(for instance `hCost_nonneg (7, 7)` for the untyped variant, `gapCostN_nonneg 6 (-10) 0`
without the lower bound) and requires every error to lie before that block. A wrong
counterexample, or a mutant whose statement does not parse, fails the test; this was
checked by injecting both. The other 20 mutants change a definition, a modulus or a bound
inside a longer statement, and their evidence is the failed compile only.
