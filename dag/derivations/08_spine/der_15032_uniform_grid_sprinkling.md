# DER-15032 · Uniform `A × B` Grid Sprinkling U-Statistic Moments, Sharp `1 / (2 N)` Variance Bound, and Pushforward vs Re-Sampling Separation

Test 2 (`H_lorentz`, part 3) of the Hypothesis `H` reconstruction on `S0_lean_core_host` (zero new `terms_catalog` keys).

## 1. Record

- **Lean 4.33.0 core module:** [`fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean`](../../../fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean) (`WitnessedDifference.LorentzSprinklingObstruction`).
- **Primary theorems:**
  - `grid_K1_closed`, `grid_K2_closed_Q`
  - `meanR_eq_pGrid`, `grid_moments_concrete_witnesses`, `pGrid_square_bias_bound`
  - `meanSqR_eq_pGrid_sq_add_varGrid`
  - `varGrid_uniform_bounds`, `varGrid_sharp_at_N2`, `tailFrac_chebyshev_bound`
  - `boost_pushforward_preserves_tuple_hatR`
  - `boosted_grid_resampling_and_collapse`
- **Lean `#print axioms` scope:** `{propext, Quot.sound}` only (zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`).
- **Executable finite replay:** [`code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs`](../../../code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs) (`enumerate_grid_tuples_moments`, `p_grid_closed`, `gamma_grid_closed`, `var_grid_closed`, `rect_grid_order_frac`, `event_tuple_hat_r`, `audit_no_tie_grid_to_rank_fibres`) and [`code/rust/checks/checks_g07/tests/test_lorentz_sprinkling_obstruction.rs`](../../../code/rust/checks/checks_g07/tests/test_lorentz_sprinkling_obstruction.rs) (`der15032_uniform_grid_sprinkling_exact_tuple_enumeration_and_transport_separation`, `killed_semantic_mutations_and_typed_refusals`). Note: `enumerate_grid_tuples_moments` bounds sample size (`MAX_GRID_SAMPLE_N = 32`) and total pair work (`MAX_GRID_PAIR_WORK = 5_000_000`) before exponentiation and allocation, refusing `A = 1, B = 1, N = 1_000_000` with `Err(Refused::DomainBound { param: "sample_size_n", ... })`.
- **Statement mutations:** `M04_der15032_pGrid_22_claims_7_8_identical_tie`, `M05_der15032_varGrid_223_drops_overlap_cov`, `M06_der15032_varGrid_claims_strict_quarter_bound` in [`code/rust/checks/checks_g09/tests/test_lorentz_sprinkling_obstruction_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_lorentz_sprinkling_obstruction_mutations.rs) (3 mutated source files rejected by the compiler under `OMEGA_TEST_LEAN_MUTATIONS=1`), plus semantic controls 1–3 in `test_lorentz_sprinkling_obstruction.rs`.
- **Read-only legacy provenance:** linked directly to `WitnessedDifference.MyrheimMeyer` (`DER-12612`, `diamond_ordering_fraction`); audited against `theory_of_finite_quantum_mechanics@8938928218` (`lean4/FrontierMyrheimMeyer.lean`, Mathlib-dependent, not copied).
- **Terms (`holds_on`):** `S0_lean_core_host` (`OWE-01`), with equal tuple weights `(A * B)^(-N)` on `(Fin A × Fin B)^N` declared explicitly as a chosen term of this discrete sampling test.
- **Claim version:** `v1` (every pre-declared moment formula, variance bound `C = 1/2`, and concrete fixture verified exactly).
- **Layer:** exact finite combinatorial U-statistic moments and transport vs re-sampling distinction; nothing here assumes a continuum Poisson sprinkling process.

## 2. Declared Sampling Terms, Coordinate Convention, Comparison Class, and Cost Measure

- **Declared chosen sampling term:** equal tuple weights `(A * B)^(-N)` over all `(A * B)^N` ordered `N`-tuples drawn with replacement from `{0, ..., A - 1} × {0, ..., B - 1}` (`allTuples (gridSites A B) N`). Two drawn sites `p, q` satisfy `siteComparable p q = true` iff `p ≠ q` and `((p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2))`; identical-site ties (`p = q`) are counted as `0`.
- **Estimator:** `\hat{R}_N(xs) = (2 / (N (N - 1))) * tupleRelCount xs`.
- **Coordinate convention for transport:** in `boost_pushforward_preserves_tuple_hatR`, events are in explicit **`(t, x)` coordinates** (`u = t - x`, `v = t + x`, `boostEvent a b`).
- **Comparison class & cost measures:** finite tuple averages (`meanR`, `meanSqR`, `tailFrac`), square-grid bias `|p_{M,M} - 1/2|`, U-statistic variance `V_{A,B,N}` vs `(2 N + 5) / (18 N (N - 1))` and `1 / (2 N)`, and i.i.d. re-sampling vs deterministic full-grid `rectGridOrderFrac A B` under `A = max(1, ⌊k M⌋₊)`, `B = max(1, ⌊M / k⌋₊)`.

## 3. Verified Statements and Independent Exhaustive Rust Enumerations

1. **Exact pair probability & square-grid bias (`meanR_eq_pGrid`, `pGrid_square_bias_bound`):**
   - `meanR A B N = p_{A,B} = ((A + 1)(B + 1) - 4) / (2 A B)` for all `A, B ≥ 1`, `N ≥ 2`.
   - On square grids `A = B = M ≥ 2`: `p_{M,M} - 1/2 = (2 M - 3) / (2 M^2)` and `|p_{M,M} - 1/2| ≤ 1 / M`.
   - Concrete witnesses: `p_{2,2} = 5/8` (distinguished from `7/8` under identical-site ties and `1/8` under strict-both inequalities), `p_{2,3} = 2/3`.
2. **Exact single-overlap covariance & U-statistic variance (`grid_K2_closed_Q`, `meanSqR_eq_pGrid_sq_add_varGrid`):**
   - `gamma_{A,B} = (A^2 - 1)(B^2 - 1) / (36 A^2 B^2)` (`gamma_{2,2} = 1/64`, `gamma_{2,3} = 1/54`).
   - `meanSqR A B N = p_{A,B}^2 + V_{A,B,N}` with `V_{A,B,N} = (2 p(1 - p) + 4(N - 2) gamma) / (N (N - 1))`.
   - Independently verified by exhaustive tuple enumeration in Rust:
     * `(A=2, B=2, N=3)` (`64` tuples): `mean_r = 5/8`, `var_r = 17/192` (dropped-overlap mutant gives `5/64 != 17/192`).
     * `(A=2, B=3, N=4)` (`1,296` tuples): `mean_r = 2/3`, `var_r = 4/81` (dropped-overlap mutant gives `1/27 != 4/81`).
3. **Sharp uniform variance bound `C = 1/2` & finite Chebyshev tail (`varGrid_uniform_bounds`, `varGrid_sharp_at_N2`, `tailFrac_chebyshev_bound`):**
   - For all `A, B, N ≥ 2` and `eps > 0`:
     `V_{A,B,N} ≤ (2 N + 5) / (18 N (N - 1)) ≤ 1 / (2 N)`,
     `tailFrac A B N eps ≤ min(1, V_{A,B,N} / eps^2) ≤ 1 / (2 N eps^2)`.
   - Sharpness at `N = 2`: `2 * V_{M,M,2} = 1/2 - 2 * (p_{M,M} - 1/2)^2`.
4. **Pushforward vs boosted-grid re-sampling separation (`boost_pushforward_preserves_tuple_hatR`, `boosted_grid_resampling_and_collapse`):**
   - Pushing forward any finite `(t, x)` event tuple by any normalized orthochronous boost (`0 < doppler a b`) preserves `eventTupleRelCount` and `eventHatR` identically tuple by tuple.
   - Re-sampling on a boosted grid `A = max(1, ⌊k M⌋₊)`, `B = max(1, ⌊M / k⌋₊)`: on square grids `rectGridOrderFrac M M = (M + 3) / (2 (M + 1))` matches `MyrheimMeyer.diamond_ordering_fraction`; at `B = 2`, `p_{A,2} = 3/4 - 1 / (4 A)` vs `r_{A,2} = 3/4 + 1 / (4 (2 A - 1))`; at `k ≥ M`, `boostedB M k = 1` (grid collapse along `v`), yielding `p_{A,1} = 1 - 1/A` and `r_{A,1} = 1`.

## 4. Claim Hygiene Summary

1. **What it supports:** exact finite-tuple moments `p_{A,B}`, `gamma_{A,B}`, `V_{A,B,N}`, sharp uniform bound `1 / (2 N)`, finite Chebyshev tail bound, exact tuple pushforward invariance at every `k > 0`, and explicit attribution of boosted-grid bias to grid collapse (`B = 1` when `k ≥ M`).
2. **What it does not support:** zero finite-grid bias on a fixed `A × B` lattice (bias vanishes only as `A, B → ∞`, contrasting with exact zero-bias `DER-15033`), or continuum Poisson measure construction.
3. **The narrowest defensible claim:** on `(Fin A × Fin B)^N` under declared equal tuple weights `(A * B)^(-N)` with distinct weakly ordered site pairs, `meanR = p_{A,B}`, `meanSqR = p_{A,B}^2 + V_{A,B,N}`, `V_{A,B,N} ≤ (2 N + 5) / (18 N (N - 1)) ≤ 1 / (2 N)`, and `tailFrac ≤ min(1, V_{A,B,N} / eps^2)`, while boost pushforward preserves `\hat{R}_N` identically and re-sampling distortion arises from `v`-grid collapse.
4. **The next test needed:** eliminate finite-grid bias completely via the exact permutation-pair Random 2D Order model on uniform `S_N × S_N` (`DER-15033`), keeping its continuum diamond sprinkling reading explicitly separated on its declared terms.
