# DER-15041 · Complete 380-Interval and 410-Minimizer-Pair HaPPY Joint Audit

Wave 2 Test 3 (`H_bridge`, slice `2 / 3`). Reconciles the baseline interval census from [`fm/lean/Sciences/Physics/Relativity/HappyMincut.lean`](../../../lean4/BlackHoles/HappyMincut.lean) (`DER-12801`) with a joint audit over all `380` contiguous boundary intervals and all `410` interval-minimizer `(start, len, mask)` pairs (`64` bulk node assignments per interval).

## 1. Record

| Artifact | Path / Symbol | Verification scope | Terms (`holds_on`) |
|---|---|---|---|
| Lean 4.33.0 core module | [`fm/lean/Derivations/BlackHoles/HappyThreeReadings.lean`](../../../fm/lean/Derivations/BlackHoles/HappyThreeReadings.lean) (`BlackHoles.HappyThreeReadings`) | All `380` interval cuts, all `410` minimizing masks (`mincut76_masks_s0..s3_ok`, `happy_baseline_380_410_and_d5_orbits_exact`, `happy_baseline_380_410_exact`, `happy_allIntervals380_mincut_matches_minMasksNoMod`), `16` kernel-verified `PartnerCert` + `gf2RankB` additivity + `ReportDescent` witness pairs (`happy_witness_*`; `55` public + `253` private theorems = `308` total strictly within `{propext, Quot.sound}`) | `S0_lean_core_host` (`OWE-01`) |
| Unsigned HaPPY source | [`fm/lean/Sciences/Physics/Relativity/HappyMincut.lean`](../../../lean4/BlackHoles/HappyMincut.lean) (`DER-12801`) | `happy_patch_380_intervals_entropy_vs_mincut`: `340` equalities, `40` unit deficits | `S0_lean_core_host` (`OWE-01`) |
| Executable finite Rust oracle | [`code/rust/math/information_theory/information/happy_three_readings.rs`](../../../code/rust/math/information_theory/information/happy_three_readings.rs) | `run_full_happy_audit`, `check_happy_baseline_counts`, `audit_cut_pair` across all `410 / 410` minimizer pairs | `S0_lean_core_host` (`OWE-01`) |
| Finite Rust replay suite | [`code/rust/checks/checks_g07/tests/test_happy_three_readings.rs`](../../../code/rust/checks/checks_g07/tests/test_happy_three_readings.rs) | `full_380_interval_and_410_minimizer_joint_audit`, [`test_happy_mincut.rs`](../../../code/rust/checks/checks_g07/tests/test_happy_mincut.rs) | `S0_lean_core_host` (`OWE-01`) |
| Statement-mutation suite | [`code/rust/checks/checks_g09/tests/test_happy_three_readings_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_happy_three_readings_mutations.rs) | Killed `M03_d0_b_tie_asymmetry_swapped` and `M06_minimizer_pair_count_380_instead_of_410` under `OMEGA_TEST_LEAN_MUTATIONS=1` | `S0_lean_core_host` (`OWE-01`) |

- **Layer separation:** formal distinction (exact rank-nullity identities `c_grav - M_partner = (c_grav - dim E) + dim(ker f)`, `c_grav - S_QM = u + v - h - t`, `jointRank = l_b_dim + M_partner`, `ReportDescent` lower bounds), operational specification (`410` cut-open `(Side_A, Side_B)` instances from minimizing masks in `0..63`), and performed witnessing (finite audit over all `410` pairs in Rust and `16` certificate-checked pairs plus all `380`/`410` baseline counts and cuts in Lean).

## 2. Task, Comparison Class, and Cost Measure

- **Task:** audit every contiguous proper boundary interval `(start, len)` (`start in 0..19`, `len in 1..19`, `380` total) and every bulk cut mask `mask in 0..63` achieving `c_grav = intervalMincut start len`, recording `(S_QM, c_grav, M_partner, dim E, dim ker f, u, v, h, t, m_0, r_0_*, d_0_*, M_comp, jointRank, z_x0_feasible)` and measuring tie sensitivity on intervals with multiple minimizing cuts.
- **Comparison class and cost measure:** same `ReportDescent.Answers Q mem' T` comparison class (`mem' : Fin (2^20) -> Fin K`) with memory alphabet cost `K` bounded below by `2^M_partner <= K` (`happy_witness_pairs_report_descent_bounds`).

## 3. Code-First Baseline Verification (`380` Intervals, `410` Pairs)

Confirmed directly against `HappyMincut.lean`, `BlackHoles.HappyThreeReadings`, and `test_happy_three_readings.rs`:

| Metric | Observed count / value | Lean / Rust verification |
|---|---:|---|
| Contiguous proper intervals (`start in 0..19, len in 1..19`) | `380` | `happy_patch_380_intervals_entropy_vs_mincut`, `happy_baseline_380_410_exact`, `check_happy_baseline_counts` |
| Intervals with `S_QM(A) = c_grav(A)` | `340` | `happy_patch_380_intervals_entropy_vs_mincut`, `check_happy_baseline_counts` |
| Intervals with `S_QM(A) + 1 = c_grav(A)` | `40` | `happy_patch_380_intervals_entropy_vs_mincut`, `d5DeficitUnionCount = 40` |
| Minimizing `(start, len, mask)` pairs (`64` masks checked per interval) | **`410`** | `mincut76_masks_s0_ok..s3_ok`, `happy_allIntervals380_mincut_matches_minMasksNoMod`, `totalPairs = 410` (`M06` kills mutating `410` to `380`), `rows.len() == 410` |
| Tied intervals (`> 1` minimizing mask per interval) | `30` | `tiedIntervals = 30`, `tied_intervals == 30` |
| Minimizer pairs inside the `40` deficit intervals | `70` | `d5DeficitUnionPairs = 70`, `def_pairs == 70` |
| Cut-size histogram `c_grav in {1, 2, 3, 4, 5}` (`380` intervals) | `[50, 90, 110, 100, 30]` | `cutHist = [50, 90, 110, 100, 30]`, `audit_regge_to_cut_scope` |
| Strict-deficit counts for `len in {8, 9, 10, 11, 12}` | `[5, 10, 10, 10, 5]` | `defsByLen = [5, 10, 10, 10, 5]`, `def_by_len == [5, 10, 10, 10, 5]` |
| First mismatch in frozen `allIntervals380` `(start, len)` order | **`start = 0, len = 10, S_QM = 3, c_grav = 4`** | `firstDefSL = some (0, 10)`, Rust `first_start_len` |
| First mismatch in length-major `(len, start)` order | **`start = 2, len = 8, S_QM = 4, c_grav = 5`** | `firstDefLS = some (2, 8)`, Rust `first_len_start` |

## 4. Exact Identities Across All `410` Pairs and `16` Lean `PartnerCert` Witnesses

1. **Exhaustive `410 / 410` Rust verification (`full_380_interval_and_410_minimizer_joint_audit`):** every `(start, len, mask)` minimizer pair re-sews to `canonical_signed_boundary_gens20()` and satisfies:
   - `c_grav = m_partner + (c_grav - dim_e) + dim_ker_f`
   - `c_grav = s_qm + u + v - h - t`
   - `joint_rank_qt = l_b_dim + m_partner`
   - `m_partner = s_qm` (because `dim_ker_f = 0` and `dim_e = s_qm` on all `410 / 410` HaPPY minimizer pairs)
   - `m_comp = len - s_qm`
   - `z_x0_feasible = true` (the secondary classical cut equation `Z * x = sigma` admits a checked solution `x_0` on all `410 / 410` pairs).
2. **Kernel-verified `16` Lean `PartnerCert` witness pairs (`witnessCerts16`, `happy_witness_summary_eq`, `happy_witness_identities_ties_and_mechanisms`, `happy_witness_pairs_report_descent_bounds`):**
   - `8` strict-deficit orbit-representative pairs `[(0,10,6), (0,10,15), (1,9,6), (1,9,15), (2,8,4), (2,11,12), (2,11,15), (2,12,31)]` (`c_grav - dim_e = 1, d_0_e = 1`),
   - `6` equality-representative pairs `[(0,1,0), (0,2,0), (0,4,2), (0,5,2), (0,6,2), (0,8,6)]` (`c_grav = dim_e = M_partner = S_QM`, `u = v = h = t = d_0_e = d_0_b = d_0_all = 0`),
   - `2` `D_5`-mapped `(0, 10)` image pairs `[(6,10,24), (6,10,29)]` confirming orbit invariance.
   All `16` pairs verify `rowIdOk`, constructive `gf2RankB (qRows ++ tRows) = gf2RankB qRows + M_partner` rank additivity, and `PartnerCert` upper + `2^M_partner <= K` lower bounds over `Fin (2^20)`. Each compact certificate passes `verifyCompactCert && verifyCompactRepFull`, binds `(start, len, mask)` to `witnessPairSpecs16` and `minMasksNoMod` + `buildCutSidesCached`, and derives `kaOps`, `kbOps`, `kazOps`, `kbzOps`, `eBasisZ`, and `(h, t, u, v)` inside `computeWitnessAudits16`.

## 5. Tie Sensitivity Across the `30` Tied Intervals

| Quantity | Tied intervals differing | Invariant / witness details |
|---|---:|---|
| `M_partner` | `0 / 30` | `tie_m_partner == 0`, Lean `tieMPartnerDiff = false` |
| `(dim E, dim ker f)` | `0 / 30` | `tie_e_kerf == 0`, Lean `tieDimEDiff = false` |
| `(u, v)` (`dim K_A, dim K_B`) | `30 / 30` | `tie_uv == 30`; e.g., `(0, 10, 6)` has `(u, v) = (0, 1)` vs `(0, 10, 15)` has `(u, v) = (1, 0)` |
| `(r_0_b, d_0_b)` (side-`B` classical probe defect) | `30 / 30` | `tie_b_cl == 30`; `(0, 10, 6)` has `d_0_b = 1` vs `(0, 10, 15)` has `d_0_b = 0` (`M03_d0_b_tie_asymmetry_swapped` kills swapping `(1, 0)` to `(0, 1)`) |

## 6. Claim Hygiene Summary

1. **What it supports:** on the 20-qubit HaPPY patch, all `380` intervals (`340` equalities, `40` unit deficits) and all `410` minimizing surface masks (`30` tied intervals) satisfy exact algebraic decompositions `c_grav - M_partner = (c_grav - dim E) + dim(ker f)`, `c_grav - S_QM = u + v - h - t`, `jointRank = l_b_dim + M_partner`, `M_partner = S_QM`, and `z_x0_feasible = true`, with `M_partner` invariant across all `30` tied intervals while `(u, v)` and `(r_0_b, d_0_b)` vary across tied cuts.
2. **What it does not support:** claiming that `dim(ker f) = 0`, `h = t = 0`, or cut-tie invariance of `M_partner` hold generically beyond this 20-qubit patch (Control 2 in `DER-15040` shows `t = 1` separates `M_partner` from `S_QM`).
3. **The narrowest defensible claim:** the Rust audit checks all `410 / 410` interval-minimizer pairs, Lean verifies all `380` baseline intervals (`intervalMincut` matching `minMasksNoMod` on all `380` intervals), all `410` minimizing masks, and `16` full `PartnerCert` witnesses (`gf2RankB` additivity + `2^M_partner <= K` bounds) across `55` public (`308` total) theorems strictly within `{propext, Quot.sound}`, and `M03` / `M06` statement mutations fail to compile under `checks_g09`.
4. **The next test needed:** classify what causes all `40` strict deficits (`70` pairs), enforce the strict `(d_0, d_1, z, w)` cohomology gate on the 6-pentagon tree, verify `|D_5| = 10` orbits and covariance, and integrate the `TFQM` / Gate 0 (`DER-15009`) correspondence scope (`DER-15042`).
