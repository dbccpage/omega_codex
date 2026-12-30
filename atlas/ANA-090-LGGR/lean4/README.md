# LGGR Lean corpus

Use `import LGGR` for all nine volumes or `import LGGR.Core` for the Lean-only
developments. Lake pins Lean and Mathlib to 4.35.0. All LGGR source dependencies
are in this directory. The base for this migration is
`2ff5f71567429b04af9d45fb427965242d2bb6e2`.

From this directory, with Elan and Rust on the path:

```sh
lake exe cache get \
  Mathlib.Analysis.Normed.Lp.PiLp Mathlib.Analysis.Normed.Operator.Basic \
  Mathlib.Analysis.Real.Sqrt Mathlib.LinearAlgebra.FiniteDimensional.Basic \
  Mathlib.LinearAlgebra.LinearIndependent.Lemmas \
  Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Tactic.Abel \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.FinCases \
  Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Order.Setoid.Basic \
  Mathlib.Data.Matrix.Mul Mathlib.Algebra.Order.Field.Rat Mathlib.Algebra.Order.Ring.Abs \
  Mathlib.Algebra.GroupWithZero.Action.Pi Mathlib.Algebra.BigOperators.Ring.List \
  Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.BigOperators.Group.Finset
lake build LGGR LGGR.Audit LegacyVolumes
```

The historical module names remain import shims. `LGGRI` also supplies the
historical contingency names and the scoped boundary-bijection notation.
New work can use the namespaced table and Mathlib's `Equiv` through
`LGGR.boundaryEquiv`. The audit prints selected dependencies and checks
the corpus against Lean's standard logical principles `propext`, `Quot.sound`
and `Classical.choice`.

## Reading order and mathematical provenance

| Volume | Lean source | Standard mathematics | Construction and terms |
| --- | --- | --- | --- |
| [I](../paper.md#volume-i) | [EvaluatedPathKernels](LGGR/EvaluatedPathKernels.lean), [Contingency](LGGR/Contingency.lean), [NumberedClaims](LGGR/NumberedClaims.lean) | Setoid quotients, finite distributivity, Hamming distance, and Fréchet bounds for a 2×2 table | The boundary-slice bijection and contribution identities are explicit hypotheses. List multiplicities are counted. Rates require a positive denominator. The numbered claims retain the original finite examples. |
| [II](../paper.md#volume-ii) | [JointCarriers](LGGR/JointCarriers.lean) | Kernel equivalence of a product report and the universal property of a quotient | A decoder for the global verdict and agreement with a chosen conjunction are distinct requirements. The three action sets supply a finite pairwise-intersection witness with empty triple intersection. |
| [III](../paper.md#volume-iii) | [DescentAndTransport](LGGR/DescentAndTransport.lean), [PhoneFixtures](LGGR/PhoneFixtures.lean) | Image factorization, equal-kernel transport, permutation invariance and radix representation | Equal fibers admit a bijection on realized reports. A specified transport still has to agree with those reports. Both phone fixtures have totals `(3, 1, -2)`. |
| [IV](../paper.md#volume-iv) | [FiniteStages](LGGR/FiniteStages.lean) | Finite image factorization, compatible inverse-system residues, and balanced representatives | The compatible residues represent −1/3 in the 2-adic interpretation. Lean proves the integer congruences and the absence of one integral representative. The overlap proof checks an explicit scalar primal–dual identity. |
| [V](../paper.md#volume-v) | [RationalProjections](LGGR/RationalProjections.lean), [ObserverVisibility](LGGR/ObserverVisibility.lean) | Best approximation in ℓᵖ, norm comparisons, kernels and twisted graph coboundaries | Soundness is tested on a specified family of realizable defects. A cycle cochain is realizable precisely when its accumulated forcing is in the image of identity minus holonomy, also for a proper nonzero fixed space. |
| [VI](../paper.md#volume-vi) | [GramProbes](LGGR/GramProbes.lean), [MathlibBridge](LGGR/MathlibBridge.lean) | Gram kernels, exact centered differences for a quadratic, and sign-cube orthogonality | Exact rational queries at nonzero step size recover the Gram response. The bridge identifies the rational operator with Mathlib matrix multiplication by the transpose and proves their kernels agree. |
| [VII](../paper.md#volume-vii) | [FiberBounds](LGGR/FiberBounds.lean) | Chebyshev radius on an integer interval, cycle dual certificates, and retractions | Total decoding uses a fallback for unrealized reports. The arithmetic checks about contextual fraction use supplied values. |
| [VIII](../paper.md#volume-viii) | [Streaming](LGGR/Streaming.lean) | Telescoping, hereditary witnesses under list inclusion, and graph cochains | Collision and prefix witnesses persist under the stated extensions. Endpoint bounds and prefix bounds pose different queries. Repair reflection requires the commuting backward map and left inverse stated in Lean. |
| [IX](../paper.md#volume-ix) | [ChordSquare](LGGR/ChordSquare.lean), [CheckChordSquare](CheckChordSquare.lean) | Cycle parities over two elements, constrained Hamming weight and finite decision trees | Separate face repairs can fail globally. A successful two-flip repair can pass through a broken face. Two completions can share the minimum cost while their edit sets are disjoint. In the three-instrument model, any cheapest read attains the worst-case cost when both completions can be repaired and successful edits are disjoint. |

[Report](LGGR/Report.lean) owns the signed Boolean defect, report collisions,
and the common repair pullback. [ResidualQuotient](LGGR/ResidualQuotient.lean)
keeps the declared-zero construction needed for residual-valued operations.
The Mathlib bridge identifies report equality with `Setoid.ker`, product-report
equality with the meet of kernels, and list kernel composition with semiring
distributivity. It also gives a weighted ℓ¹ lower bound from a bounded
functional annihilating the repair map. Project contributions here are
the selection of carriers, counterexamples, and comparisons on declared
terms. The standard constructions in the table have their usual meanings.
The scalar examples in `OmegaCore` use integer subtraction as their model.

## Volume IX executable replay

Lean enumerates candidate edits and tests the two face parities. Rust
enumerates vertex labelings and tests the allowed edge mask. Compare their
answers on every label and mask:

```sh
mkdir -p .lake
rustc --edition=2021 -D warnings ../code/chord_square_census.rs -o .lake/chord-square
.lake/chord-square
.lake/chord-square --rows > .lake/chord-square.rust.rows
lake env lean --run CheckChordSquare.lean > .lake/chord-square.lean.rows
diff -u .lake/chord-square.lean.rows .lake/chord-square.rust.rows
```

The cost histogram in order zero, one, two, infeasible is `256, 512, 120, 136`.
The hidden-pair histogram in order equal finite, unequal finite, exactly one
feasible, both infeasible is `144, 248, 104, 16`. The executable comparison
is a replay on this graph. The proof of the priced-read bound is in
`LGGR.ChordSquare.cheapest_read`.

## Verification for this migration

Lean 4.35.0 passed `lake build LGGR LGGR.Audit LegacyVolumes`. The audit
checked 1,373 theorem declarations, including private and generated lemmas.
Both Volume III claim-link checks passed. Rust compiled with warnings denied,
and its 1,024 minimum-cost rows matched Lean's byte for byte.
