---
id: "DER-15021"
code: "SPINE-TEST1C-SAMPLE-VS-DRIFT"
title: "Regime B vs Regime C Reasoning Refinement: Fixed-Population Sample Coverage Bounds Versus Row-Preserving Record-Growth Drift Stalls"
stage: "08_spine"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ResidueRefinement"
lean_file: "fm/lean/WitnessedDifference/ResidueRefinement.lean"
parents:
  - "DER-13004"
  - "DER-13005"
  - "DER-15020"
rust_checks:
  - "code/rust/math/information_theory/information/residue_refinement.rs"
  - "code/rust/checks/checks_g07/tests/test_residue_refinement.rs"
  - "code/rust/checks/checks_g09/tests/test_residue_refinement_mutations.rs"
holds_on:
  - "S0_lean_core_host"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-15021: Fixed-Population Sample Coverage (Regime B) vs Drift Stalls (Regime C)

Wave 2 Test 1c (`H_refinement`, Reasoning leg) on pinned post-#337 base `17dab78b`.
This derivation separates two regimes that behave oppositely as `N` grows:

- **Regime B (Fixed population, `N` sampled records under a fibre-constant report `q`):**
  unvisited coverage error shrinks monotonically with explicit rational `1 / (1 + N p_min)`
  bounds (and without-replacement domination over i.i.d. sampling).
- **Regime C (Row-preserving record growth under fixed channels):**
  new records can conflict with earlier records, yielding an exact residue accounting law and
  explicit non-decay families that refute every `C / N^k` (`k >= 1`) decay bound.

## 1. Mathematical Statement

**Claim label: DERIVED.** Layer: formal finite probability inequalities over exact rationals
`FiniteHermitianization.Q` and exact finite counting over `Reasoning.ReportClosure`.

### Regime B1 — Constructive `Option Int` Sample Decoder and Distinct-Draw Coverage

Under `FibreConstant q a` (`q x = q y -> a x = a y`), define `sampleDecode q a samples rho`
returning `some (a y)` for the first sampled record `y` with `q y = rho` and `none` if `rho`'s
fibre is unvisited, and `unvisitedCount q samples` counting records in unvisited fibres.

1. `sampleDecode_sound`: every `some v` answer equals `a x`.
2. `sampleDecode_visited_exact`: every visited fibre decodes to `some (a x)`.
3. `unvisitedCount_mono`: extending `samples` never increases `unvisitedCount`.
4. `distinct_draws_cover_all_fibres`, `distinct_draws_sharp_of_min_fibre`,
   `distinct_draws_worst_case_sharp`, and `distinct_draws_single_fibre_sharp`: if every fibre has
   size `>= w_min` (`w_min >= 1`), any duplicate-free list of at least `n - w_min + 1` records
   achieves `unvisitedCount = 0`. Conversely, for ANY report map `q` with minimum fibre size
   `>= w_min` and an achieved fibre of exact size `w_min`, sampling all `n - w_min` records outside
   that fibre leaves `w_min > 0` records unvisited (`distinct_draws_sharp_of_min_fibre`). Realizing
   an explicit witness requires either `2 * w_min <= n` (2-fibre witness
   `distinct_draws_worst_case_sharp`, certifying `forall x, w_min <= |fibre(x)|`) or `w_min = n`
   (single-fibre constant witness `distinct_draws_single_fibre_sharp`, `0` draws leaving `n`
   unvisited); intermediate pairs `n / 2 < w_min < n` (such as `(n, w_min) = (3, 2)`) admit no
   partition of `n` into fibres all of size `>= w_min`.

### Regime B2 — Three Separated Probabilistic Miss Measures and Binomial Domination

1. **Division-free core induction (`nat_bernoulli_inv_bound`):**
   for all `u <= v` and `N : Nat`, `(v - u)^N * (v + N * u) <= v^(N + 1)`.
2. **Exact rational hyperbolic bound (`q_one_sub_pow_mul_le_one`, `q_one_sub_pow_le_inv`):**
   for `0 <= p <= 1` in `Q`, `(1 - p)^N * (1 + N p) <= 1` and `(1 - p)^N <= 1 / (1 + N p)`.
3. **Three explicitly separated miss measures (must not be conflated):**
   - *Measure 1 — Named-fibre miss (`named_fibre_miss_bound`):*
     for `0 < p_min <= p <= 1`, `(1 - p)^N <= (1 - p_min)^N <= 1 / (1 + N p_min)`.
   - *Measure 2 — Expected missing mass under the same test law (`expected_missing_mass_bound`):*
     when `sum_i p_i = 1` and `p_min <= p_i <= 1`,
     `sum_i p_i (1 - p_i)^N <= (1 - p_min)^N <= 1 / (1 + N p_min)`.
   - *Measure 3 — All-fibre coverage miss union bound (`all_fibre_union_miss_bound`):*
     for `c = ps.length` fibres with `p_min <= p_i <= 1`,
     `min(1, sum_i (1 - p_i)^N) <= min(1, c / (1 + N p_min))`.
   - *Explicit countercheck (`two_equiprobable_fibres_refutes_unscaled_all_fibre_bound`):*
     for `c = 2` equiprobable fibres `ps = [1/2, 1/2]` at `N = 1`, exact all-fibre miss is `1`,
     refuting the unscaled bound `1 / (1 + N p_min) = 2/3 < 1`, while the scaled union bound
     `min(1, 2 / (1 + 1/2)) = 1` holds.
4. **Without-replacement binomial domination (`without_replacement_binomial_le_iid`):**
   for `w <= n` and `N <= n`, `choose (n - w) N * n^N <= choose n N * (n - w)^N`
   (equivalently `C(n - w, N) / C(n, N) <= (1 - w / n)^N`).

### Regime C — Row-Preserving Record Growth and Non-Decay Witnesses

1. **Exact one-record residue law (`record_append_residue_law`):**
   appending record `N` to a fixed family `F` satisfies
   `R_{N+1} = R_N + 2 * conflictsWithLast F a`.
2. **Duplicate-channel stall (`duplicate_channel_stall`):**
   repeating a constant channel `t` times on `n = 2` conflicting records keeps `R_t = 2` and
   `¬ Recoverable` for every `t`.
3. **Drift return family (`drift_return_family_quadratic_residue`,
   `drift_return_refutes_every_polynomial_decay`):**
   on `N` visits sharing a constant report with drifting readout `a(i) = a_0 + i * delta`
   (`delta != 0`), ordered residue is exact `R_N = N(N - 1)`. For every `C : Nat` and `k >= 1`,
   at `N = max(2, 2 C + 1)` both `R_N / N^2 >= 1/2` and `C / N^k < 1/2` hold in `Q`, excluding
   every polynomial `C / N^k` decay bound.
4. **Fixed-capacity modulo collision (`fixed_capacity_modulo_collision`):**
   for `n > 2^b`, the `b`-bit modulo channel `x mod 2^b` collides on `(0, 2^b)` for `idReadout n`,
   forcing `¬ Recoverable`.

## 2. Lean 4 Correspondence and Dependencies

Module: `WitnessedDifference.ResidueRefinement` (`fm/lean/WitnessedDifference/ResidueRefinement.lean`).
Dependencies verified via `#print axioms` on every exported theorem: strictly within
`{propext, Quot.sound}` (zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `admit`,
zero `native_decide`).

## 3. Rust Replay and Statement-Mutation Checks

- Kernel: `code/rust/math/information_theory/information/residue_refinement.rs` (`sample_decode`,
  `unvisited_record_count`, `binomial_bigint`, `audit_probabilistic_coverage`,
  `verify_without_replacement_grid`, `audit_drift_return_family`; exact `BigInt`/`BigRational`,
  zero floats, checked arithmetic and typed `Refused`).
- Finite check suite: `code/rust/checks/checks_g07/tests/test_residue_refinement.rs`
  (`der15021_regime_b_sample_coverage_and_regime_c_drift_stalls`: verifies `Option<i128>`
  decoding, `n - w_min + 1` sharpness, Bernoulli core across `1 <= v <= 10`, `c = 2, N = 1`
  countercheck, asymmetric 3-fibre coverage for `N = 0..=20`, exact without-replacement
  domination across `818` grid points for `1 <= n <= 12`, duplicate-channel stalls, quadratic
  drift `N = 0..=20` with polynomial-decay refutation grid, and modulo collisions for `b = 1..=5`).
- Lean statement mutations (`code/rust/checks/checks_g09/tests/test_residue_refinement_mutations.rs`):
  `M04` (dropping fibre count `c` in `all_fibre_union_miss_bound`) and `M05` (dropping `delta != 0`
  in `drift_return_family_quadratic_residue`) — both rejected by Lean 4.33.0 under
  `OMEGA_TEST_LEAN_MUTATIONS=1`.

## 4. Terms and Claim Hygiene Summary

Terms: `S0_lean_core_host` only.

1. **What it supports:** Under a fixed finite population with `FibreConstant q a`, coverage miss
   decays as `O(1 / (1 + N p_min))` for named fibres and expected missing mass, and as
   `min(1, c / (1 + N p_min))` for all-fibre coverage, with without-replacement sampling
   dominated by i.i.d. sampling. Under row-preserving record growth with fixed channels (Regime C),
   residue obeys `R_{N+1} = R_N + 2 * conflictsWithLast`, and explicit duplicate-channel, drift,
   and fixed-capacity modulo families exclude every `C / N^k` decay bound.
2. **What it does not support:** It does not claim that arbitrary real-world language-model
   deployments satisfy `FibreConstant q a` or fixed-population i.i.d. sampling, nor does it collapse
   the three distinct miss measures into a single unscaled bound.
3. **Narrowest defensible claim:** `H_refinement` on the reasoning leg is regime-separated:
   explicit decay rates hold in Regime A (appended separating/alternating channels) and Regime B
   (fixed-population sampling under `FibreConstant`), while explicit counterexamples refute
   unconditional decay in Regime C (fixed channels under record growth or drift).
4. **Next test needed:** Audit whether empirical or cross-leg refinement schedules maintain
   separating channels (Regime A) or fixed fibre constancy (Regime B) rather than entering
   Regime C fixed-capacity drift.
