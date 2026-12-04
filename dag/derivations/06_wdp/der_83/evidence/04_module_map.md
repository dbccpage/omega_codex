
# One Way of Seeing — Phase 4: Lean and Python module map

Status: blueprint; counts are planned from the Phase 3 sources (`seam_slices.md`), to be replaced by receipt counts after the build. Module names were agreed at stop point 3 (the brief's suggested per-slice names are not used).

## 1. Lean modules

| Module | Path | Imports | Slices | Planned theorem count | Receipt | DAG node |
|---|---|---|---|---|---|---|
| `OmegaCodex.Core` | `fm/lean/OmegaCodex/Core.lean` | none | S1, S2, S3, S6, list-form dual bound, B1 (one sector) | 62 | `dag/derivations/06_wdp/lean_receipts/omega_codex_core_verification.json` | DER-83 |
| `OmegaCodex.Recovery` | `fm/lean/Math/OmegaCodex/Recovery.lean` | `OmegaCodex.Core` | S4, S7 | 31 | `dag/derivations/06_wdp/lean_receipts/omega_codex_recovery_verification.json` | DER-84 |
| `OmegaCodex.Bridge` | `fm/lean/Math/OmegaCodex/Bridge.lean` | `OmegaCodex.Recovery`, `WitnessedDifference.GaussianIntQuantumReadout`, `WitnessedDifference.DaggerObserverPairing` | S5, S8, B1, B2, B3 | 29 | `dag/derivations/06_wdp/lean_receipts/omega_codex_bridge_verification.json` | DER-85 |

Planned totals: 122 new theorems; 1276 + 122 = 1398 theorems across 54 + 3 = 57 modules (Derived from the planned sources; receipts decide). Review repairs after c38a5ff add 23 (Core 9, Recovery 3, Bridge 11): 145 theorems in the three modules, 1421 across the 57.

### 1a. Theorem names per module (planned)

| Module | Theorems |
|---|---|
| `Core` | `vadd_comm`, `vsub_eq_neg_vsub`, `vsub_eq_vadd_vneg`, `vadd_vzero`, `vsub_vzero`, `vzero_vadd`, `vzero_vsub`, `vadd_self`, `vsub_self`, `vadd_vneg_self`, `vadd_vsub_self`, `vsub_vadd_vsub`, `vadd_vadd_right`, `vsub_vadd_right`, `vadd_vsub_right`, `vsub_vsub_right`, `vadd_vadd_vadd`, `vsub_vadd_vadd`, `vadd_vsub_vsub`, `vsub_vsub_vsub`, `vsmul_zero_cast`, `vsmul_succ`, `vsmul_neg`, `four_sq`, `cost_vzero`, `cost_head`, `decompose`, `disjoint_head_rest`, `supported_rest`, `weightedCount_congr`, `counting_cost_forced`, `weight_equal_along_relabeling`, `sector_bound`, `pairingOn_le_costOn`, `pairing_le_countCost`, `countCost_e1`, `countCost_e2`, `countCost_fplus`, `countCost_fminus`, `probeBound_fplus`, `probeBound_fminus`, `pr_correlators`, `pr_account_reaches_four`, `prob4_normalized`, `prob4_marginal_left`, `prob4_marginal_right`, `prob4_nonneg`, `basis_defect_four`, `comparison_changes_total`, `countCost_double`, `countCapacity_doubling`, `e1_independent_of_fminus`, `fminus_not_independent_of_e1`, `e1_certificate_family`, `fminus_certificate_unique`, `nonneg_pairs_self_dual`, `nonneg_pair_splits`, `axis_of_unit_cost`, `signed_permutation_of_counting_invariant`, `counting_symmetries_are_signed_permutations`, `staging_bool_ext`, `nlSwapPair_involutive`, `nlSwap_involutive`, `nlSwapPair_neg`, `nlSwap_vneg`, `nlSwapPair_cost`, `nlSwap_countCost`, `nlSwap_not_additive`, `nlSwap_changes_counting_readout`, `iabs_of_nonneg`, `iabs_third_order_sum_zero` (71) |
| `Recovery` | `int_sq_nonneg`, `sq_sum_le_twice`, `chsh_sq_le_eight_of_bitClause`, `counting_table_violates_bitClause`, `all_agree_table_meets_bitClause`, `counting_table_capacity_eight`, `counting_account_violates_bitClause`, `law_of_upper_half`, `cap_vzero`, `cap_vneg`, `cap_double`, `pol_symm`, `pol_double_right`, `pol_add_left`, `pol_add_right`, `pol_vzero_left`, `pol_vneg_left`, `pol_smul_nat`, `pol_smul_left`, `pol_smul_right`, `pol_self`, `cap_smul_sq`, `cap_expand`, `le_mul_of_nonneg_of_one_le`, `mul_le_neg_of_nonneg_of_le_neg_one`, `pol_eq_zero_of_independent`, `independent_of_pol_zero`, `independent_iff_pol_zero`, `reciprocity_of_law`, `bit_clause_of_law`, `chsh_sq_le_eight_of_law`, `chsh_sq_le_eight_scaled_of_bitClause`, `bit_clause_scaled_of_law`, `chsh_sq_le_eight_scaled_of_law` (34) |
| `Bridge` | `sqrt2_squares_to_two`, `conj_involutive`, `sqrt2_times`, `rt2double_add`, `quartic_rival_not_conserved`, `conjugate_state_divergence`, `conjugate_readout_reverses_order`, `cross_identity`, `quadratic_readout_conserves`, `quadratic_readout_sqrt2_homogeneous`, `quadratic_readout_conserves_normalized`, `quadratic_readout_is_sqrt2_homogeneous`, `conservation_on_grid`, `conjugate_sqrt2_homogeneous_on_grid`, `rt2mul_comm`, `rt2conj_mul`, `rt2mul_assoc`, `gConj_mul`, `gMid_not_multiplicative`, `quadCapacity_conserves`, `quadCapacity_nonneg`, `quadCapacity_reciprocity`, `countCapacity_violates_law`, `polarization_identity`, `sum_sq_identity`, `gram_pairing_is_polarization`, `gram_capacity_conserves`, `no_integer_scalar_squares_to_two`, `shared_part_has_no_integer_normalizer`, `pairing_from_law`, `counting_third_order_sum_zero`, `indefinite_capacity_conserves`, `weak_positivity_does_not_give_pairing`, `no_counting_symmetry_mixes_sectors`, `ratCap_conserves`, `sq_scale`, `ratProbe_bound`, `ratF_bound`, `ratG_bound`, `rational_chsh_example_scaled` (40) |

### 1b. Declarations that are definitions, not theorems (not counted)

| Module | Definitions |
|---|---|
| `Core` | `iabs`, `Staging`, `vadd`, `vsub`, `vneg`, `vsmul`, `vzero`, `comparison`, `unitStage`, `SupportedOn`, `DisjointSupport`, `DisjointAdditive`, `NonnegHomogeneous`, `SignSymmetric`, `NoRepeat`, `weightedCount`, `pairingOn`, `costOn`, `ProbeBoundOn`, `e1`, `e2`, `fplus`, `fminus`, `countCost`, `pairing`, `ProbeBound` (+ `Decidable` instance), `chsh`, `prob4`, `countCapacity`, `Independent2`, `NonnegPair` (+ instance) |
| `Recovery` | `BitClause` (+ instance), `CapacityConservation`, `UpperHalf`, `Doubling`, `Nonneg`, `Independent`, `Reciprocity`, `pol` |
| `Bridge` | `Rt2`, `rt2zero`, `rt2one`, `sqrt2`, `rt2add`, `rt2sub`, `rt2mul`, `rt2conj`, `rt2double`, `rt2pos` (+ instance), `rt2lt` (+ instance), `gQuad`, `gConj`, `gMid2`, `cmpPlus`, `cmpMinus`, `Sqrt2Homogeneous`, `grid`, `conservesOn`, `c1`, `c2`, `quadCapacity`, `indefiniteCapacity` |

### 1c. Glossary rows and where they are checked

| Glossary row | Module and theorems |
|---|---|
| 2.0 scalars | `Bridge`: `Rt2`, `sqrt2_squares_to_two`, `conj_involutive`, `sqrt2_times` |
| 2.1 window, 2.2 staging | `Core`: `Staging`, `unitStage`, `decompose`, `disjoint_head_rest`, `supported_rest`; the identities `vadd_*`, `vsub_*`, `vsmul_*` |
| 2.4 counting cost | `Core`: `counting_cost_forced`, `cost_head`, `cost_vzero`, `weight_equal_along_relabeling`, `countCost_double` |
| 3.1 probe, 3.2 observation | `Core`: `sector_bound`, `pairingOn_le_costOn`, `pairing_le_countCost`, `pr_correlators`, `prob4_*` |
| 4.1 receipt, 4.2 isolation | `Core`: `e1_certificate_family`, `fminus_certificate_unique`, `e1_independent_of_fminus`, `fminus_not_independent_of_e1` |
| 4.3 capacity | `Core`: `countCapacity`, `countCapacity_doubling`, `four_sq`; `Recovery`: `cap_double`, `cap_smul_sq`, `pol_self`; `Bridge`: `quadCapacity`, `gram_pairing_is_polarization` |
| 5.1 re-presentation | `Core`: `counting_symmetries_are_signed_permutations`, `nonneg_pairs_self_dual`, `nonneg_pair_splits`; `Bridge`: `no_counting_symmetry_mixes_sectors` |
| 5.2 comparison | `Core`: `comparison`, `comparison_changes_total`, `basis_defect_four`; `Bridge`: `cmpPlus`, `cmpMinus`, `no_integer_scalar_squares_to_two`, `shared_part_has_no_integer_normalizer` |
| 5.3 readout | `Bridge`: `quartic_rival_not_conserved`, `conjugate_state_divergence`, `conjugate_readout_reverses_order`, `quadratic_readout_conserves`, `quadratic_readout_conserves_normalized`, `conservation_on_grid` |
| 5.4 closure | `Recovery`: `bit_clause_of_law`, `chsh_sq_le_eight_of_law`; `Bridge`: `quadCapacity_conserves`, `pairing_from_law` |
| Move 1 | `Recovery`: `Independent`, `Reciprocity`, `independent_iff_pol_zero`, `reciprocity_of_law`; `Core`: `Independent2` and the S3 witnesses |
| Move 2 | `Recovery`: `CapacityConservation`, `UpperHalf`, `law_of_upper_half`, `pol_*`, `cap_expand`; `Bridge`: `countCapacity_violates_law`, `quadCapacity_conserves`, `gram_capacity_conserves` |
| Negative boundaries | `Core`: `iabs_third_order_sum_zero`; `Bridge`: `counting_third_order_sum_zero`, `indefinite_capacity_conserves`, `weak_positivity_does_not_give_pairing`, `no_counting_symmetry_mixes_sectors` |

## 2. `lakefile.toml` fragment

```toml
# One Way of Seeing seam modules; core only, no Mathlib.
[[lean_lib]]
name = "OmegaCodex"
srcDir = "lean"
roots = [
  "OmegaCodex.Core",
  "OmegaCodex.Recovery",
  "OmegaCodex.Bridge"
]
```

`defaultTargets` is left unchanged; the library builds with `lake build OmegaCodex`. Build order inside the library: `Core`, `Recovery`, `Bridge` (import order).

## 3. Receipts and the axiom policy

| Receipt | Module | Allowed axioms | Generation (same checker and flags as the 44 `WitnessedDifference` receipts) |
|---|---|---|---|
| `dag/derivations/06_wdp/lean_receipts/omega_codex_core_verification.json` | `OmegaCodex.Core` | `propext`, `Quot.sound` | `python scripts/check_primitive_difference.py --module OmegaCodex.Core --receipt dag/derivations/06_wdp/lean_receipts/omega_codex_core_verification.json` |
| `dag/derivations/06_wdp/lean_receipts/omega_codex_recovery_verification.json` | `OmegaCodex.Recovery` | `propext`, `Quot.sound` | `--module OmegaCodex.Recovery --receipt dag/derivations/06_wdp/lean_receipts/omega_codex_recovery_verification.json` |
| `dag/derivations/06_wdp/lean_receipts/omega_codex_bridge_verification.json` | `OmegaCodex.Bridge` | `propext`, `Quot.sound` | `--module OmegaCodex.Bridge --receipt dag/derivations/06_wdp/lean_receipts/omega_codex_bridge_verification.json` |

Expected `#print axioms` (Derived from the proof scripts, confirmed by the receipt): theorems proved by `decide` alone report no axioms; theorems using `funext`, `omega`, `simp`, or `split` report `propext` and `Quot.sound`; no theorem reports `Classical.choice` (every case split uses a `Decidable` instance in scope). The three modules are registered in the checker's module table with this policy, the same way the `WitnessedDifference` modules are registered (a listed edit to `scripts/check_primitive_difference.py`; its exact form is read at implementation). CI gains three `--verify-receipt` calls.

## 4. Python check: `scripts/check_omega_codex_seam.py`

Standard library only. Every value is recomputed independently of Lean, from the definitions of the glossary. Exit code 0 only if every check passes; `--report PATH` writes the JSON report.

| Function | What it recomputes | Witnessed value it must reproduce |
|---|---|---|
| `iabs`, `count_cost`, `pairing`, `prob4`, `chsh` | the two-sector counting account on integer pairs | — |
| `check_counting_account()` | costs of `e1`, `e2` (1, 1), bounds of `(1, 1)`, `(1, −1)`, correlators `(1, 1, 1, −1)`, readout sum 4, basis defect 4, the four `prob4` tables (nonnegative, sum 4, both marginals 2), comparison totals 2 ↦ 4 and 4 ↦ 4 | S2 |
| `check_independence(limit=20)` | `b·cost(e1) ≤ cost(b·e1 + a·(1, −1))` for all `|a| ≤ limit`, `1 ≤ b ≤ limit`; the violation at `(a, b) = (−1, 1)` for the reversed pair; the certificate family `(1, s)`, `s ∈ {−1, 0, 1}`, for `e1`; the single certificate of `(1, −1)` among the nine probes in `{−1, 0, 1}²` | S3 |
| `check_bit_clause()` | `(2E_I)² + (2E_II)²` on the counting table (8) and the all-agree table (4); `S² ≤ 2·((2E_I)² + (2E_II)²)` on a grid of correlators in `{−1, 0, 1}⁴` | S4 |
| `check_signed_permutations(limit=2)` | all additive maps determined by `(T e1, T e2)` with entries in `[−limit, limit]`, cost-preserving on the 25 stagings `{−2..2}²`: exactly the eight signed permutation pairs survive | S6 |
| `check_pair_scalars()` | `Rt2` arithmetic as tuples; the quartic numbers (25, 337, (100, 0), (9608, 0), 1348/2500 ≠ 2402/2500); the conjugate state values `(137, ±48)`, `(152, ∓48)`, sums `(289, 0)`, midpoint `(274, 0)`, `(304, 0)`; `gMid2(1, 1) = (6, 0)`, `gMid2(3, 2) = (34, 0)`, `36 ≠ 68`; positivity and order on `(−1, 1)`, `(2, −1)`, `(2, 2)`; no integer `s` with `s² = 2` for `|s| ≤ 1000` | S5 |
| `check_conservation_grid()` | the 625-pair grid for `gQuad`, `gConj`, `gMid2` under the `√2`-scaled comparison; `√2`-homogeneity of `gQuad` and `gConj` on the 25-pair grid | S5, S7 |
| `check_polarization()` | the polarization and sum-square identities on `{−5..5}²`; the quadratic capacity law on `{−3..3}⁴`; the counting capacity violates the law at `(e1, e2)` | S8 |
| `check_boundaries()` | the third-order sum of `iabs` on `{0..6}³` is zero; the indefinite capacity values `1, 1, 6, −2`; the mixing map `T e1 = (1, 1)` is not cost-preserving | B1, B2, B3 |

## 5. Tests: `tests/test_omega_codex_seam.py`

`unittest`, standard library only; imports the script's functions.

| Test | Expectation |
|---|---|
| `test_counting_account_values` | the S2 values above |
| `test_independence_one_way` | `e1` independent of `(1, −1)` on the grid; the reverse fails at `(−1, 1)` |
| `test_certificates` | three certificates for `e1`, one for `(1, −1)` |
| `test_bit_clause_tables` | 8 > 4 on the counting table, 4 ≤ 4 on the all-agree table; `S² ≤ 8` on every grid point that meets the clause |
| `test_signed_permutations_exactly_eight` | eight survivors |
| `test_quartic_not_conserved_quadratic_conserved` | 1348/2500 → 2402/2500 versus 1 → 1 |
| `test_conjugate_state` | the pair values and the midpoint failure of multiplicativity |
| `test_conservation_grid` | 625 passes for each of the three readouts |
| `test_polarization_and_gram` | identities on the grid; the counting capacity violates the law |
| `test_boundaries` | third-order sum zero; indefinite values; mixing map rejected |
| `test_mutations_rejected` | a table entry changed (`e = 2`) fails nonnegativity; a probe `(2, 0)` fails the bound and reads `e1` above its cost; a readout `g(c) = c⁴` fails conservation at `(3, 4)`; a map with `T e1 = (1, 1)` fails cost preservation; a conservation check with `rt2double` applied once instead of twice fails |

Existing suites unchanged. The receipt mutation test (`OMEGA_TEST_LEAN_MUTATIONS=1 python -m unittest discover -s tests -p "test_lean_receipts.py" -v`) covers the three new receipts once they are registered.

## 6. Commands

```text
lake build OmegaCodex
python scripts/check_primitive_difference.py --module OmegaCodex.Core --verify-receipt
python scripts/check_primitive_difference.py --module OmegaCodex.Recovery --verify-receipt
python scripts/check_primitive_difference.py --module OmegaCodex.Bridge --verify-receipt
python scripts/check_omega_codex_seam.py --report evidence_local/omega_codex_seam_report.json
python -m unittest discover -s tests -p "test_omega_codex_seam.py" -v
python scripts/validate_derivation_dag.py --run-checks
OMEGA_TEST_LEAN_MUTATIONS=1 python -m unittest discover -s tests -p "test_lean_receipts.py" -v
```

(The report path is local output; `evidence/` is not written.)

