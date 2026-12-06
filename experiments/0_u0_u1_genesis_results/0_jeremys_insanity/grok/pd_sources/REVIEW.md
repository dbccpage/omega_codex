# Primitive-difference Lean sources

Review copy for a later pass. The three files below are byte copies of the unprefixed sources. The anomalon tree was not edited. Nothing here was elaborated with `lake`. This folder is not one of the Grok cosmos packets G01–G40, and it does not discharge a DAG claim.

PR #1042 review update. Direct Lean 4.33.0 checking with warnings treated as errors succeeded for `primitive_difference.lean`. A census of all 71 named theorems reported dependencies contained in `{propext, Quot.sound}`. The three deposited source hashes match the table below. The other two modules still require the recorded external imports. See the [review commands](../REVIEW.md).

Source root, read 2026-12-06:

`C:\Users\a343o\source\repos\anomalon_v0.1-main\anomalon_v0.1-main`

That tree contains five `.lean` files, all in the root. No other `.lean` file sits under it. No file whose name contains `lg006` sits under it. The header names `os/primitive_difference.yaml` and a Rust `ValidatedFiniteCarrier`; no file of either name sits under that tree.

## Dedup

Five files, three texts. UTF-8, LF, no CR, no BOM. The copy kept the unprefixed name in each pair, because the sibling module is `primitive_difference` and the kept import is the bare `import primitive_difference`.

| File | Bytes | Lines | SHA-256 | Deposit |
| --- | ---: | ---: | --- | --- |
| `primitive_difference.lean` | 38276 | 980 | `BEFD30CB8FF4A865E5009D26753A8506B6F2FE41DD60B1C5FD3E8CC346326804` | kept |
| `primitive_difference_finite.lean` | 13431 | 256 | `B1B97B4C3E5A2D6ECB8A3F6868E6D53B26B16A7AE0406522A6D3F95831FACCCC` | kept |
| `finite_cochain_complex.lean` | 18996 | 432 | `7E8EB081AD4AAB3DF82C7362D2595A70B1E84FE83CCCF1F5AC140BCE33150914` | kept |
| `000_pa000_primitive_difference_finite.lean` | 13435 | 256 | `F96DA57AFDE41AAEB1C48826F631EB4AA3C5891FC51424B1E2E1778BB54EDAF9` | dropped |
| `000_pa000_finite_cochain_complex.lean` | 19001 | 433 | `5D93CF4A1E16BFD58BAC7A0C6DFA00CB56F615AF104B4DD8B3B74FD3F80A8F29` | dropped |

`primitive_difference.lean` has no twin.

`primitive_difference_finite.lean` and `000_pa000_primitive_difference_finite.lean` differ on line 2 only. The kept line is `import primitive_difference`. The dropped line is `import «primitive_difference»`. From `namespace OmegaCore` onward both files are 229 identical lines.

`finite_cochain_complex.lean` and `000_pa000_finite_cochain_complex.lean` differ in the header only. From `namespace OmegaCore` onward both files are 428 identical lines. The header differences are:

1. Line 2 quotes the module in the dropped file: `import «primitive_difference»`.
2. The two `lg006` imports are swapped. The kept order is `lg006_pointed_obstruction_classifier`, then `lg006_primitive_obstruction_pipeline`. The dropped file imports the pipeline module first.
3. The dropped file has one extra blank line before `namespace OmegaCore`. That blank line, plus the two guillemets on line 2 (four UTF-8 bytes), accounts for the five-byte size gap.

Destination hashes were re-read after the copy and match the three kept rows.

## `primitive_difference.lean`

No `import`. Namespace `OmegaCore`.

`PrimitiveDifference α β` is `δ : α → α → β`, a predicate `Zero` on `β`, and the three laws `zero_refl`, `zero_symm`, `zero_trans`. `ZeroRel` is `Zero (δ x y)`. The file proves that relation is an equivalence, builds `ResidualQuotient` from the setoid, and gives `classOf`.

`DeltaCongruent` is the condition under which `δ` descends to a map on classes. `deltaFactor` is that map. The file proves existence iff congruence, uniqueness of the factor, and refusal of a factor when congruence fails. The same pattern is repeated modulo a `Setoid` on the codomain (`DeltaCongruentMod`, `deltaFactorMod`).

`boolAllZeroNonconstant` is the Bool witness: `δ x _ = x` and `Zero` is always true. `boolAllZeroNonconstant_not_deltaCongruent` shows congruence would force `true = false`. `boolAllZeroNonconstant_no_factorization` is the matching refusal.

`InvariantCongruent` says a map `φ : α → γ` is constant on `ZeroRel` pairs. `invariantFactor` is the descended map. `localGreenGlobalRed_pair_obstruction` says: if `φ` is invariant and `ψ` is not, then `φ` factors through the quotient and the pair map `x ↦ (φ x, ψ x)` does not. The witness form adds a zero-related pair on which `ψ` takes two values.

`contextFingerprintPD κ φ` is a primitive difference on `κ × α` whose `δ` is the equality `φ x.2 = φ y.2` and whose `Zero` is the identity predicate on `Prop`. `contextLocal` and `contextGlobal` both read the second component. `localGreenGlobalRed_context_obstruction_of_witness` applies the pair obstruction when `φ x = φ y` and `ψ x ≠ ψ y`.

`QuotientCompatiblePrimitiveDifference` extends the structure with `DeltaCongruent`. `PointedPrimitiveDifference` adds a point `zero` and names its class.

The scripts contain the token `omega` 13 times and the token `funext` twice. A text scan found no `sorry`, no `axiom` declaration, and no `Classical.choice`. This copy was not elaborated, so those token counts are not an axiom report. The quotient section calls `Quotient.lift` and `Quotient.mk`.

### Integer tail, from line 782

Nine definitions sit after the quotient development. Each one is an `Int` expression. The nonzero theorems are `omega` on an inequality or disequality hypothesis. The comments name interference, a product defect, contextuality, a CPTP trace norm, holonomy, authority, decoherence, threshold repair, and a classical limit. The proved equations are the rows below.

| Definition | Expression | Nonzero hypothesis |
| --- | --- | --- |
| `interferencePrimitiveDifference` | `(w1 + w2 + delta_int) - (w1 + w2)` | `delta_int ≠ 0`. A simp lemma says the expression equals `delta_int`. |
| `productDefectPrimitiveDifference` | `w_ab * total - marg_a * marg_b` | `w_ab * total ≠ marg_a * marg_b` |
| `contextualityPrimitiveDifference` | `local_prod - global_target` | `local_prod ≠ global_target` |
| `cptpTraceNormPrimitiveDifference` | `dist_orig - dist_cptp` | `dist_orig > dist_cptp` |
| `holonomyCurvaturePrimitiveDifference` | `flat_hol - nonabelian_hol` | `flat_hol ≠ nonabelian_hol` |
| `authorityNonPromotionPrimitiveDifference` | `derived_score - auth_sealed` | `derived_score ≠ auth_sealed` |
| `gellMannDecoherencePrimitiveDifference` | `total_prob - diag_sum` | `total_prob ≠ diag_sum` |
| `thresholdRepairCapacityPrimitiveDifference` | `physical_defects - repair_absorbed` | `physical_defects > repair_absorbed` |
| `classicalLimitPrimitiveDifference` | `phase_state - classical_proj` | `phase_state ≠ classical_proj` |

The Gell-Mann block also specializes the two weights to `d11 + d22 + 2 * d12` and `d11 + d22`, proves the residual equals `2 * d12`, and proves that residual is zero exactly when `d12 = 0`. Its own comment says the definition encodes no probability, positivity, or normalization.

The product-defect comment writes a quotient by `W`. The definition multiplies through and subtracts `marg_a * marg_b`. The contextuality comment names the pair `+1` and `-1`. The theorem keeps a general disequality. The authority comment names `derived_score > 0` and `auth_sealed = 0`. The theorem keeps a general disequality.

## `primitive_difference_finite.lean`

`import Mathlib` and `import primitive_difference`. Namespace `OmegaCore.PrimitiveDifferenceFinite`.

`restrict P S` is the same `δ` and `Zero` on the subtype `{x // S x}`. `restrict_zeroRel` is `Iff.rfl`. `DeltaCongruentOn` is `DeltaCongruent` of that restriction. `deltaFactorOn_exists_iff_deltaCongruentOn` and `no_deltaFactorOn_of_not_deltaCongruentOn` apply the general factor theorems to `restrict P S`. `localGreenGlobalRedOn_pair_obstruction` and `localGreenGlobalRedOn_pair_witness` apply the general pair theorems to the same restriction.

`classReps` has type `List α → List α` under `[DecidableRel P.ZeroRel]`. On `x :: xs` it drops `x` when some already-kept representative is `ZeroRel` to `x`, and otherwise conses `x`. The theorems are `classReps_cons`, `mem_of_mem_classReps`, `classReps_covers`, `classReps_pairwise`, `classReps_classOf_nodup`, `classReps_classOf_mem_iff`, and `residualQuotient_reps_enumerate`. The comment above the definition says the recursion is quadratic and cites PR #694. That cost sentence is a comment.

The module comment names Rust checkers (`validate_delta_congruence`, `delta_factors_through_quotient_on_domain`, `local_green_global_red`) and obligation labels PD-L4, PD-L6, and PD-L7. Those Rust names were not opened for this deposit.

A text scan of this file found no `sorry`, no `axiom`, no `Classical.choice`, no `omega`, and no `funext`.

## `finite_cochain_complex.lean`

Imports:

```lean
import Mathlib
import primitive_difference
import «lg006_pointed_obstruction_classifier»
import «lg006_primitive_obstruction_pipeline»
```

The two `lg006` modules are not in the five-file source tree, so this file does not elaborate from the deposit alone. `gammaQuot_classOf_eq_computed_gamma` rewrites with `PrimitiveObstructionPipeline.gammaQuot_classOf`, a name supplied by the missing pipeline import.

`FiniteCochainComplex` carries three dimensions, maps `d0` and `d1` on function types `Fin n → ℚ`, linearity fields for both maps, and `d1 (d0 x) = 0`. The namespace then proves the zero, negation, addition, and subtraction consequences, and scalar multiplication for `d0`.

`cochainDifference` builds a `PrimitiveDifference` on `Fin c1_dim → ℚ`. Its `δ` is pointwise subtraction. Its `Zero` holds of `v` when some potential `pot` satisfies `d0 pot = v`.

`gammaRaw q` is `0` when `d1 q = 0` and `1` otherwise. `gammaL1 q` is `∑ i, |d1 q i|`. Both are proved `InvariantCongruent` for `cochainDifference`.

`d0LinearMap` packages `d0` as a linear map. `cochainDifference_zero_iff_mem_range` ties the zero predicate to range membership. `wl1 w r` is `∑ i, w i * |r i|`, with nonnegativity for `w i ≥ 0` and a zero criterion for `w i > 0`.

`phi1Residuals` is the set of those weighted values on residuals `ω - d0 α`. `IsPhi1` says a rational is in that set and is a lower bound. The comment above `wl1` says uniqueness, nonnegativity, descent, and the zero criterion are the proved contents, and that a primal-dual certificate witnessing `IsPhi1` is deferred.

A local `instance decidableEqPiFin` decides equality of `Fin n → A` by `funext`. The scripts contain `funext` 19 times and `omega` 3 times. A text scan found no `sorry`, no `axiom` declaration, and no `Classical.choice`.

## Left open for the next review

- Elaborate the three files in a project that supplies Mathlib and the two missing `lg006` modules, then print axioms on the quotient theorems and on `decidableEqPiFin`.
- Open the Rust checkers named in the finite-file header before treating PD-L4, PD-L6, or PD-L7 as a checked correspondence.
- Keep the integer tail on the equations in the table above when a later note uses those definition names.
