# DER-15031 · Ray-Dependent Box Escape, Contracting Null-Ray Countermodel, and Exact `2^(m+1)` Lattice Denominator

Test 2 (`H_lorentz`, part 2) of the Hypothesis `H` reconstruction on `S0_lean_core_host` (zero new `terms_catalog` keys).

## 1. Record

- **Lean 4.33.0 core module:** [`fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean`](../../../fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean) (`WitnessedDifference.LorentzSprinklingObstruction`).
- **Primary theorems:**
  - `expanding_u_ray_box_escape`
  - `inverse_boost_v_ray_box_escape`
  - `contracting_null_ray_countermodel`
  - `lattice_one_step_not_integer_multiple`
  - `threeFifths_iter_unit_timelike_exact`
- **Lean `#print axioms` scope:** `{propext, Quot.sound}` only (zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`).
- **Executable finite replay:** [`code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs`](../../../code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs) (`escape_step_bound`, `audit_escape_and_lattice`) and [`code/rust/checks/checks_g07/tests/test_lorentz_sprinkling_obstruction.rs`](../../../code/rust/checks/checks_g07/tests/test_lorentz_sprinkling_obstruction.rs) (`der15031_ray_escape_contracting_countermodel_and_2_pow_m_plus_1_denominators`).
- **Statement mutations:** `M02_der15031_contracting_ray_claims_forward_escape` and `M03_der15031_lattice_den_claims_4_pow_m` in [`code/rust/checks/checks_g09/tests/test_lorentz_sprinkling_obstruction_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_lorentz_sprinkling_obstruction_mutations.rs) (2 mutated source files rejected by the compiler under `OMEGA_TEST_LEAN_MUTATIONS=1`), plus semantic control 4 in `test_lorentz_sprinkling_obstruction.rs`.
- **Read-only legacy provenance:** odd-numerator / power-of-2 coprimality arithmetic (`2^(2m) + 1`, `2^(m+1)`) adapted cleanly to Lean 4.33.0 core from `theory_of_finite_quantum_mechanics@8938928218` (`fm/lean/Math/LinearAlgebra/LorentzBoost.lean`), correcting the spatial sign convention to match `WitnessedDifference.CausalOrder` (`boost(5/4, 3/4, 1, 0) = (5/4, -3/4)`, NOT `(5/4, +3/4)`).
- **Terms (`holds_on`):** `S0_lean_core_host` (`OWE-01`), over the `CausalOrder` rational `(t, x)` carrier.
- **Claim version:** `v1` (all pre-declared constants and formulas verified without adjustment).
- **Layer:** formal distinction and structural obstruction / countermodel on `(1+1)` rational events; nothing here is a continuum manifold or dynamical field theory.

## 2. Explicit Coordinate Convention, Task, Comparison Class, and Cost Measure

- **Coordinate convention:** every event `e : Event := Q × Q` is in **`(t, x)` coordinates** (`e.1 = t`, `e.2 = x`), with explicit `(u, v)` correspondence `u = t - x`, `v = t + x`, `t = (u + v) / 2`, `x = (v - u) / 2`, and `l1NormEvent (t, x) = |t| + |x|`.
- **Task:**
  1. Certify an explicit step bound for forward box escape `|t_m| + |x_m| > R` on expanding `u`-rays (`u ≠ 0`) under `k = doppler a b > 1`.
  2. Exhibit a bounded infinite forward-closed orbit on the contracting null ray (`u = 0`) that escapes under the inverse boost `(a, -b)`.
  3. Certify one-step rectangular lattice non-preservation and the exact reduced denominator `2^(m+1)` (not `4^m`) along the `threeFifthsBoost` orbit of `(1, 0)`.
- **Comparison class and cost measures:**
  - Step count `m ≥ ⌊R / (|u(e)| * (k - 1))⌋₊ + 1` in `L^1` box norm `|t| + |x|` via constructive `qFloorNat` and Bernoulli inequality `qPow k m ≥ 1 + m (k - 1)`.
  - Positive integer denominators `d` representing `(iterBoost (5/4) (3/4) (1, 0) m).1` and `.2` (`2^(m+1) ∣ d`).

## 3. Verified Statements

1. **Expanding `u`-ray escape (`expanding_u_ray_box_escape`):** For `Normalized a b`, `k = doppler a b > 1`, `R > 0`, and `uCoord e = e.1 - e.2 ≠ 0`, every `m ≥ escapeStepBound R (qAbs (uCoord e)) k` satisfies `R < |t_m| + |x_m|`.
2. **Contracting null-ray countermodel (`contracting_null_ray_countermodel`, `inverse_boost_v_ray_box_escape`):** On `e = (1, 1)` in `(t, x)` coordinates (corresponding to `(u, v) = (0, 2)`), `iterBoost (5/4) (3/4) (1, 1) m = (1 / 2^m, 1 / 2^m)` satisfies `|t_m| + |x_m| = 2 / 2^m ≤ 2` for every `m : Nat`, showing boundedness alone does not force forward escape without finiteness or `u ≠ 0`; under the inverse boost `(5/4, -3/4)`, `v = 2` expands by `2^m` and escapes any `R > 0` for `m ≥ escapeStepBound R 2 2`.
3. **One-step lattice non-preservation & exact `2^(m+1)` denominator (`lattice_one_step_not_integer_multiple`, `threeFifths_iter_unit_timelike_exact`):**
   - For every rational `a > 0`, `(boostEvent (5/4) (3/4) (a, 0)).1 = (5/4) * a` equals `(z : Q) * a` for no `z : Int`.
   - For every `m ≥ 1`, on `e = (1, 0)` in `(t, x)` coordinates (corresponding to `(u, v) = (1, 1)`),
     `iterBoost (5/4) (3/4) (1, 0) m = ((2^(2m) + 1) / 2^(m+1), (1 - 2^(2m)) / 2^(m+1))`,
     both `2^(2m) + 1` and `2^(2m) - 1` are odd with `Nat.gcd · (2^(m+1)) = 1`, and every positive integer denominator `d` representing either coordinate satisfies `2^(m+1) ∣ d` (e.g., `m = 1, 2, 3` give denominators `4, 8, 16`, refuting `4^m` at `m ≥ 2`).

## 4. Claim Hygiene Summary

1. **What it supports:** exact constructive step bounds for expanding `u`-ray escape and inverse `v`-ray escape, an explicit contracting null-ray countermodel `(1, 1)` staying in `|t| + |x| ≤ 2` forever, one-step rectangular lattice failure, and exact reduced denominator `2^(m+1)` for all `m ≥ 1` on `iterBoost (5/4) (3/4) (1, 0) m`.
2. **What it does not support:** escape of arbitrary nonzero points in a single boost direction (refuted by `(1, 1)`), `4^m` denominator growth on `(1, 0)`, or continuum Lorentz-group representation theory.
3. **The narrowest defensible claim:** under `(t, x)` coordinates bound to `CausalOrder`, forward boost box escape requires `u = t - x ≠ 0` (with `(1, 1)` staying inside `|t| + |x| ≤ 2` forever while escaping under the inverse boost), and iterating `(5/4, 3/4)` on `(1, 0)` produces exact reduced denominator `2^(m+1)` for every `m ≥ 1`.
4. **The next test needed:** compare finite uniform grid sprinkling U-statistic moments and boosted-grid re-sampling (`DER-15032`) against exact permutation-pair distributional invariance (`DER-15033`).
