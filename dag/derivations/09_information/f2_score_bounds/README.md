> Moved: `ScoreBounds.lean` now lives at [fm/lean/Math/WitnessedDifference/F2/ScoreBounds.lean](../../../../lean4/WitnessedDifference/F2/ScoreBounds.lean) (module `WitnessedDifference.F2.ScoreBounds`, a `WitnessedDifference` Lake root).

# F2 Quantitative Score Controls and Horner Polynomial Bounds

## Scope and claim separation

This slice (`Milestone B`) connects the supporting quantitative Fundamental Theorem
of Calculus (`FundamentalCalculus`, `DyadicSchedules`) to the actual LGGR I section 7.1
activation score

```text
S(x) = C(x)(1 - D(x)),   S'(x) = C'(x)(1 - D(x)) - C(x)D'(x)
```

and to arbitrary Horner polynomials on `[0, 1]` reusing `DER-9133`
(`F2MinimumPolynomial.polynomial` and `F2MinimumPolynomial.polynomialDerivative`).

Two distinct obligations remain strictly separated:

1. **Original F2 local calculus (`DER-9125`, `DER-9126`, `DER-9127`, `DER-9133`):**
   local derivative and interior-maximum balance `C'(a)(1 - D(a)) = C(a)D'(a)` do not
   require Cauchy completeness or FTC.
2. **Quantitative FTC support for `S = C(1 - D)` (`ScoreBounds.lean`):**
   constructive `LinearControl` closure (`+`, `-`, negation, scalar multiplication,
   multiplication under explicit visible `BoundedBy` hypotheses on `[0, 1]`),
   quantitative F2 score remainder moduli (`scoreModulus` and `scoreUnitDefectModulus`),
   recursive Horner bounds (`polyUnitBound`, `polyDerivUnitBound`, `polyRemLip`),
   and certified dyadic Riemann-sum error bounds and `Q`-convergence for nontrivial
   rational polynomial `C, D` pairs where both `C'(1 - D)` and `-C D'` are active and
   nonconstant.

No hidden compactness or continuous-maximum theorem is assumed: every product or
score bound takes explicit visible `BoundedBy` witnesses on `UnitPoint R`, and
Horner polynomial bounds compute constructive `l1`-style coefficient bounds on `[0, 1]`.
Completing these quantitative score bounds does **not** construct a Cauchy-complete
real host or resolve `OWE-204`.

## Provenance

- Upstream historical source: LGGR I section 7.1,
  `atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md`
  at upstream revision `5a132051a6ca5f44eed0d3e72c964d524b04208f`.
- Reused Omega Codex formal modules (unmodified):
  - `fm/lean/Math/WitnessedDifference/F2/DyadicSchedules.lean`
  - `fm/lean/Math/WitnessedDifference/F2/MinimumPolynomial.lean` (`DER-9133`)
  - `fm/lean/Math/WitnessedDifference/F2/FundamentalCalculus.lean`
  - `fm/lean/Math/WitnessedDifference/F2/IntervalDomain.lean` (`DER-9127`)
  - `fm/lean/Math/WitnessedDifference/ActivationScore.lean` (`DER-9126`)

## Key theorems (`F2ScoreBounds`)

- **Modulus and `LinearControl` algebra:** `addModulus`, `scaleModulus`,
  `lipschitzModulus`, `increment_bound_of_control`, `control_add`, `control_neg`,
  `control_sub`, `control_scale`, `remainder_mul`, `productModulus`, `control_mul`.
- **F2 score `S = C(1 - D)` quantitative controls:** `score_remainder`,
  `scoreModulus`, `score_control`, `scoreUnitDefectModulus`,
  `score_control_unit_defect`, `score_controlled_unit_deriv`,
  `unit_interior_max_deriv_zero`, `score_controlled_interior_balance`,
  `score_dyadic_error_bound`, `score_oriented_dyadic_error_bound`,
  `score_dyadic_converges`, `score_ftc_accumulation`.
- **Recursive Horner polynomial controls on `[0, 1]`:** `polyUnitBound`,
  `hornerCurve_bounded`, `polyDerivUnitBound`, `hornerSlope_bounded`, `polyRemLip`
  (matching `sum_{k >= 2} (2^k - k - 1) |c_k|`), `horner_cons_remainder`,
  `horner_linear_control`, `horner_score_control`,
  `horner_score_dyadic_error_bound`, `horner_score_unit_defect_control`,
  `horner_score_unit_defect_dyadic_error_bound`,
  `horner_score_unit_defect_oriented_dyadic_error_bound`.
- **Concrete nontrivial rational score curves on `Q`:**
  - `quadScore`: `C1(x) = 1/5 + (4/5)x - (1/4)x^2`, `D1(x) = 1/10 + (1/5)x + (3/10)x^2`
    (`quadScore_both_terms_active`, `quadScore_lip_constants`,
    `quadScore_dyadic_error_bound` with constant `233/100`, `quadScore_dyadic_converges`).
  - `balancedScore`: `C2(x) = 1/4 + (1/2)x + (1/4)x^2`, `D2(x) = x - (1/4)x^2`
    (`balancedScore_unit_maximum`, `balancedScore_both_terms_active`,
    `balancedScore_interior_balance` at `x = 1/2` with common value `27/64`,
    `balancedScore_dyadic_error_bound` with constant `43/16`,
    `balancedScore_dyadic_converges`).
  - `cubicScore`: degree-3 `C3, D3` exercising Horner remainder doubling
    (`polyRemLip_cubic`, `cubicScore_both_terms_active`, `cubicScore_lip_constants`,
    `cubicScore_dyadic_error_bound` with constant `73/16`,
    `cubicScore_dyadic_converges`).

All 106 theorems compile under Lean `4.33.0` core with axiom footprint
`⊆ {propext, Quot.sound}` (`0 Classical.choice`, `0 sorryAx`).

## Executable checks

- Reusable Rust exact-arithmetic bound calculator and unit tests:
  `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --lib f2_score_bounds`
- Custody, receipt, 18-mutant Lean statement/definition mutation suite, and 643-row /
  27-corruption Lean oracle check:
  `OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_f2_score_bounds`

## Unresolved obligations

- `complete_f2_import`: `false`
- `lggr_deletion_eligible`: `false`
- `real_host_constructed`: `false` (`OWE-204` addressed in Milestone C/D)
- `completion_constructed`: `false`
