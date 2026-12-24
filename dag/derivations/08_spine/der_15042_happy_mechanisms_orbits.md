# DER-15042 · Deficit Mechanism Classification, Strict Cohomology Gate, `|D_5| = 10` Orbit Partition, and Regge-to-Cut Scope

Wave 2 Test 3 (`H_bridge`, slice `3 / 3`). Classifies every strict `S_QM < c_grav` deficit (`40` intervals / `70` minimizer pairs) across distinct obstruction mechanisms, audits the strict `F_2` cohomology gate on `star_6` vs positive controls, checks `|D_5| = 10` symmetry orbits and covariance, and connects constructively to `TFQM@8938928218:lean4/AdsHappyToyNotDualityGap.lean` and Gate 0 ([`57939fb5:fm/lean/WitnessedDifference/FiniteCorrespondenceGate.lean`](../../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean), `DER-15009`).

## 1. Record

| Artifact | Path / Symbol | Verification scope | Terms (`holds_on`) |
|---|---|---|---|
| Lean 4.33.0 core module | [`fm/lean/Derivations/BlackHoles/HappyThreeReadings.lean`](../../../fm/lean/Derivations/BlackHoles/HappyThreeReadings.lean) (`BlackHoles.HappyThreeReadings`) | Mechanism witness summary (`happy_witness_identities_ties_and_mechanisms`), `cohomology_gate_star6_trivial_vs_c3_witness`, `happy_d5_orbits_and_covariance_reps`, `bad_reflection_off_by_one_breaks_deficit`, `tfqm_*` core theorems over `FiniteHermitianization.Q`, `happy_disconnected_mutual_information_witnesses`, `gate0_regge_to_cut_scope_separation` (kernel dependencies strictly within `{propext, Quot.sound}`) | `S0_lean_core_host` (`OWE-01`) |
| Executable finite Rust oracle | [`code/rust/math/information_theory/information/happy_three_readings.rs`](../../../code/rust/math/information_theory/information/happy_three_readings.rs) | `audit_cohomology_gate`, `d5_map_*`, `audit_d5_orbits`, `heron16_area_sq`, `audit_regge_to_cut_scope`, explicit collision vector (`v in W_feas`, `F_lin(v) = 0`) verification | `S0_lean_core_host` (`OWE-01`) |
| Finite Rust replay suite | [`code/rust/checks/checks_g07/tests/test_happy_three_readings.rs`](../../../code/rust/checks/checks_g07/tests/test_happy_three_readings.rs) | `full_380_interval_and_410_minimizer_joint_audit`, `cohomology_gate_d5_orbits_covariance_and_checked_rat` | `S0_lean_core_host` (`OWE-01`) |
| Statement-mutation suite | [`code/rust/checks/checks_g09/tests/test_happy_three_readings_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_happy_three_readings_mutations.rs) | Killed `M04_reflection_off_by_one_preserves_deficit` and `M05_star6_claims_nontrivial_cohomology` under `OMEGA_TEST_LEAN_MUTATIONS=1` | `S0_lean_core_host` (`OWE-01`) |

- **Legacy provenance & adaptation note:** constructive Renyi-defect algebra (`((n - 1) / (2n)) * S_1`), orthogonal code codimensions (`2^nBdry - 2^nBulk`), and disconnected mutual-information witnesses adapt the core-compatible parts of read-only `theory_of_finite_quantum_mechanics@8938928218:lean4/AdsHappyToyNotDualityGap.lean` to Lean 4.33.0 core over `WitnessedDifference.FiniteHermitianization.Q` (zero Mathlib). The legacy source addresses unsigned Renyi/RT toy inequalities and code codimensions; the present slice separates those arithmetic bounds from signed partner-correction domain loss, classical cut-assignment collisions, `H^1(star_6; F_2) = 0`, and Gate 0 `W_6` Regge area collisions. Zero external API spend (`$0`).

## 2. Deficit Mechanism Classification (`40` Deficit Intervals / `70` Minimizer Pairs)

All four candidate mechanisms are tracked separately across all `70` strict-deficit `(start, len, mask)` pairs in Rust (`full_380_interval_and_410_minimizer_joint_audit`) and all `8` orbit-representative strict-deficit pairs in Lean (`happy_witness_identities_ties_and_mechanisms`):

| Mechanism | Condition | `70` Rust deficit pairs | `8` Lean rep pairs | Interpretation / separation |
|---|---|---:|---:|---|
| **A. Missing `Z`-probe domain** | `c_grav - dim E = 1` | **`70 / 70`** | **`8 / 8`** | One cut-wire `Z` direction lies outside `E = Lambda_Z \cap E_A \cap E_B` (`u + v = 1`) |
| **B. Transported check redundancy** | `dim(ker f) > 0` | `0 / 70` | `0 / 8` | Zero overlap between `L_B` reports and `T`; all `dim E` partner bits carry irreducible memory |
| **C. Feasible cut-assignment collision** `(x_0, x_0 XOR v)` (`v in W_feas \ {0}`, `F_lin(v) = 0`) | `d_0_e > 0` (`E`-probe targets) | **`70 / 70`** | **`8 / 8`** | Explicit non-zero `v` verified in `W_feas` annihilating `E`-probe targets (`eCollisionsOk = true`) |
| C1. Side-`B` alone collision | `d_0_b > 0` | `35 / 70` | tie-dependent | Tie-sensitive: `d_0_b = 1` on `(0, 10, 6)` vs `0` on `(0, 10, 15)` |
| C2. Combined `A \cup B` collision | `d_0_all > 0` | `0 / 70` | `0 / 8` | `d_0_all = 0` everywhere; full `(A \cup B)` probes separate all feasible cut assignments |
| **D. Symplectic pairing** | `t > 0` or `h > 0` | `0 / 70` | `0 / 8` | Absent on HaPPY patch; active in Control 2 (`DER-15040`) where `t = 1` |

Mechanism A and Mechanism C (`E`-probe collision `d_0_e = 1`) co-occur on `70 / 70` HaPPY deficit pairs, whereas Mechanism B (`dim ker f`), Mechanism D (`t`), and global collision `d_0_all` remain `0 / 70`, separating missing domain / classical one-sided probe blindness from redundancy or symplectic obstruction.

## 3. Strict Cohomology Gate (`d_1 d_0 = 0`, `d_1 z = 0`, `w d_0 = 0`, `<w, z> = 1`)

- **Gate rule:** claiming a nonzero cohomology class requires explicit `(d_0, d_1, z, w)` over `F_2` satisfying matrix-shape invariants `checkComplexShapes` (`d0 : n1 x n0`, `d1 : n2 x n1`, `z.length = w.length = n1`), `d_1 d_0 = 0`, `d_1 z = 0`, `w d_0 = 0`, and `<w, z> = 1` (`checkCohomologyWitness`, soundness theorem `checkCohomologyWitness_shapes_sound`, Rust `CochainComplexF2` + `check_cohomology_witness`).
  - Malformed-dimension negative control: `malformed_cohomology_dim_rejected` (Lean) and `cohomology_gate_d5_orbits_covariance_and_checked_rat` (Rust) verify that the oversized-row/column complex (`n0 = 1, n1 = 2, n2 = 1, d0 = [[T],[F],[T]], d1 = [[T,F,T]], z = w = [F,T]`) is rejected (`false`) instead of silently truncated.
- **HaPPY 6-pentagon tree (`star6Complex`: `6` vertices, `5` internal links, `0` 2-cells):**
  - Both `cohomology_gate_star6_trivial_vs_c3_witness` (Lean) and `audit_cohomology_gate` (Rust) verify that `applyF2Mat star6Complex.d0` surjects onto all `2^5 = 32` 1-cochains (`(im_len, total_c1) = (32, 32)`), and that **zero** `(z, w)` pair satisfies `checkCohomologyWitness star6Complex z w` (`M05_star6_claims_nontrivial_cohomology` kills flipping this gate). Thus `H^1(star_6; F_2) = 0`; the HaPPY deficit is NOT a tree-graph `H^1` cohomology class.
- **Positive cohomology controls in the same structure (`CochainComplexF2`):**
  - `c3Complex` (`3` vertices, `3` links, `0` 2-cells): `checkCohomologyWitness c3Complex [T, F, F] [T, T, T] = true`.
  - `twoLoopOneFace` (`4` vertices, `5` links, `1` 2-cell): `checkCohomologyWitness twoLoopOneFace [F, F, F, T, F] [F, F, T, T, T] = true`.

## 4. `|D_5| = 10` Dihedral Symmetry, Covariance, and Reflection Check

1. **Group action on `20` boundary qubits:** generated by 4-qubit shift rotation `q -> (q + 4) mod 20` and reflection `q -> 19 - q`, hence interval reflection `(s, len) -> ((b - s - len + 1) mod 20, len)` with `b = 19`. Both Lean (`computeBaselineD5GroupOk = true` in `happy_d5_orbits_and_covariance_reps`) and Rust (`cohomology_gate_d5_orbits_covariance_and_checked_rat`) verify all `10` dihedral elements are bijections preserving `canonicalSignedGens20`.
2. **Orbit partition (`380` intervals, `40` deficit intervals, `410` minimizer pairs):**
   - All `380` proper intervals partition into `D_5` orbits of sizes in `{5, 10}` (`d5AllOrbitSizesOk = true`, Rust `all_sizes == {5, 10}`).
   - The `40` strict-deficit intervals partition into **`5` `D_5`-orbits** of sizes **`[10, 10, 5, 10, 5]`** generated by `[(0, 10), (1, 9), (2, 8), (2, 11), (2, 12)]`.
   - Under `D_5 x Z_2` (combining `D_5` with boundary complement exchange `(s, len) <-> (s + len mod 20, 20 - len)`), Rust `audit_d5_orbits` verifies `3` orbits of sizes `[10, 20, 10]`.
   - Every `(c_grav, s_qm, m_partner, dim_e, dim_ker_f, u, v, h, t, r_0_b, d_0_b)` tuple is invariant across all `10` `D_5` group elements on all `410` minimizer pairs in Rust (`d5CovExact = true` on Lean orbit images `(6, 10, 24), (6, 10, 29)` of `(0, 10, 6), (0, 10, 15)`).
3. **Reflection off-by-one negative control (`M04`):** `bad_reflection_off_by_one_breaks_deficit` verifies `d5MapInterval 0 true 2 8 = (10, 8)` (deficit `S = 4 < 5 = c`), whereas off-by-one `badReflOffByOne 2 8 = ((19 - 2) mod 20, 8) = (17, 8)` hits an equality interval (`intervalEntropy 17 8 = intervalMincut 17 8`; `M04_reflection_off_by_one_preserves_deficit` kills mutating equality into deficit).

## 5. `TFQM` Core Port & Gate 0 (`DER-15009`) Regge-to-Cut Scope

- **Renyi defect & code orthogonal codimension (`TFQM@8938928218` constructive port over `Q`):**
  - `tfqm_renyi_defect_formula` and `tfqm_renyi_defect_pos_of_gt_one`: `tfqmRenyiDefect n S1 = ((n - 1) / (2 * n)) * S1`, strictly positive for `1 < n` and `0 < S1`.
  - `tfqm_exact_renyi_defects_one_fourth_one_third_three_eighths`: exact `Q` values `1/4, 1/3, 3/8` at `(n, S1) = (2, 1), (3, 1), (4, 1)`, cross-checked in Rust using `CheckedRat` alongside error refusal checks (`DivisionByZero`, `IndexOutOfBounds`).
  - `tfqm_code_orthogonal_codimensions`: `codeOrthogonalCodim 1 5 = 30`, `codeOrthogonalCodim 6 20 = 1048512`, `codeOrthogonalCodim 11 25 = 33552384`.
  - `happy_disconnected_mutual_information_witnesses`: disconnected mutual-information witnesses `[0, 1]` vs `[2, 3]` (`S = 2, 2, 1`, `I = 3`) vs `[0, 1]` and `[8, 9]` (`S = 2, 2, 4`, `I = 0`).
- **Gate 0 (`57939fb5:FiniteCorrespondenceGate.lean`, `DER-15009`) Regge-to-cut separation:** `gate0_regge_to_cut_scope_separation` and `audit_regge_to_cut_scope` evaluate exact squared Heron areas `flatHexStarReggeSq = 9/8` vs `curvedRightHexStarReggeSq = 3/2` on `W_6` triangulations that carry identical combinatorial graph-cut counts (`cut_hist = [50, 90, 110, 100, 30]`, HaPPY deficit lengths `[5, 10, 10, 10, 5]`), exhibiting finite geometric non-descent alongside the HaPPY cut-vs-entropy deficit.

## 6. Claim Hygiene Summary

1. **What it supports:** within `S0_lean_core_host`, all `70 / 70` HaPPY strict-deficit minimizer pairs (`40` intervals) arise from Mechanism A (`c_grav - dim E = 1`) paired with Mechanism C (`E`-probe collision `d_0_e = 1`, zero global `d_0_all` collision, zero `dim ker f`, zero symplectic `t`); `star_6` passes the strict cohomology gate negatively (`H^1(star_6; F_2) = 0`) against positive `C_3` and `twoLoopOneFace` witnesses; the `40` deficits form `5` `D_5`-orbits `[10, 10, 5, 10, 5]` (`[10, 20, 10]` under `D_5 x Z_2`) with full `410`-pair covariance and exact reflection formula; and the `TFQM` Renyi / codimension arithmetic plus Gate 0 `W_6` area separation are mechanized over `Q` and `CheckedRat`.
2. **What it does not support:** attributing HaPPY cut deficits to `star_6` graph `H^1` cohomology, equating missing `Z`-probe domain (`c - dim E`) with symplectic loss (`t`) or redundancy (`dim ker f`), or asserting a general correspondence between simplicial Regge areas and arbitrary tensor-network cuts.
3. **The narrowest defensible claim:** across `55` public (`308` total including `253` private) Lean 4.33.0 core theorems (kernel dependencies strictly within `{propext, Quot.sound}`), `3 + 4` passing `checks_g07` tests (including `CheckedRat` private-field `compile_fail` doctest and malformed-dimension cohomology rejection), and `6 / 6` killed Lean statement mutations in `checks_g09` (`M01..M06`, `3 / 3` test cases passing under `OMEGA_TEST_LEAN_MUTATIONS=1`), `DER-15040..15042` separate signed reference/sewing, `ReportDescent` partner memory `M_partner` with `gf2RankB` additivity, missing Z-probe domain, feasible cut-assignment collisions, trivial `star_6` cohomology, `|D_5| = 10` covariance, and `TFQM` / Gate 0 scope boundaries without overlap or equivocation.
4. **The next test needed:** baseline audit by `@baseline-auditor`, and later Wave 2 / Stage registration (`derivation_dag.json`, `atlas/`, `FILE_RECEIPTS.tsv`) once all parallel Wave 2 slices land cleanly.
