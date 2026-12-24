# DER-15030 · Finite Boost-Closure Structural Negative on Rational `(1+1)` Events

Test 2 (`H_lorentz`, part 1) of the Hypothesis `H` reconstruction on `S0_lean_core_host` (zero new `terms_catalog` keys).

## 1. Record

- **Lean 4.33.0 core module:** [`fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean`](../../../fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean) (`WitnessedDifference.LorentzSprinklingObstruction`, importing `WitnessedDifference.CausalOrder` and `WitnessedDifference.MyrheimMeyer`).
- **Primary theorem:** `finite_boost_closed_subset_origin` (with supporting lemmas `nullToEvent_inv`, `iterBoost_lightcone`, `iterBoost_inj_of_nonzero`).
- **Lean `#print axioms` scope:** `{propext, Quot.sound}` only (zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`).
- **Executable finite replay:** [`code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs`](../../../code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs) (`audit_finite_boost_orbit`) and [`code/rust/checks/checks_g07/tests/test_lorentz_sprinkling_obstruction.rs`](../../../code/rust/checks/checks_g07/tests/test_lorentz_sprinkling_obstruction.rs) (`der15030_finite_boost_closure_and_distinct_orbits`).
- **Statement mutation & semantic counterexample:** `M01_der15030_drops_k_ne_one_hyp` in [`code/rust/checks/checks_g09/tests/test_lorentz_sprinkling_obstruction_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_lorentz_sprinkling_obstruction_mutations.rs) (1 mutated source file rejected by the compiler under `OMEGA_TEST_LEAN_MUTATIONS=1`; since dropping `hk1` leaves `hk1` referenced in the proof body, compilation rejection is a source-regression check rather than independent semantic necessity), paired with the explicit separately checked semantic counterexample `a = 1, b = 0, S = [(1, 0)]` (`audit_identity_boost_nonzero_closed_counterexample` in [`lorentz_sprinkling_obstruction.rs`](../../../code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs): the identity boost is normalized and leaves `[(1, 0)]` forward-closed while `(1, 0) != (0, 0)`).
- **Read-only legacy provenance:** audited against `theory_of_finite_quantum_mechanics@8938928218` (`fm/lean/Math/LinearAlgebra/LorentzBoost.lean`, pure core; note opposite spatial sign `+b` vs `omega_codex`'s `-b`, not copied).
- **Terms (`holds_on`):** `S0_lean_core_host` (`OWE-01`), plus the `(1+1)` rational event carrier and boost action already imported from `WitnessedDifference.CausalOrder` (`DER-12610`).
- **Layer:** structural obstruction on embedded finite lists of `(1+1)` rational events; nothing here is a performed witnessing, a continuum Lorentzian manifold, or a claim about abstract finite poset automorphisms.

## 2. Explicit Coordinate Convention, Task, Comparison Class, and Cost Measure

- **Coordinate convention:** every event `e : Event := Q × Q` is in **`(t, x)` coordinates** (`e.1 = t`, `e.2 = x`) bound directly to `WitnessedDifference.CausalOrder`:
  - `boostEvent a b (t, x) = (a * t - b * x, a * x - b * t)`
  - `Normalized a b := a * a - b * b = 1`
  - `doppler a b := a + b` (`a - b = (doppler a b)⁻¹`)
  - null coordinates `uCoord e = e.1 - e.2 = t - x` (scaling by `k = a + b`) and `vCoord e = e.1 + e.2 = t + x` (scaling by `k⁻¹ = a - b`).
  - On `threeFifthsBoost` (`(a, b) = (5/4, 3/4)`, `doppler = 2`): `(1, 0) ↦ (5/4, -3/4)` and `(1, 1) ↦ (1/2, 1/2)`.
- **Task:** determine which finite lists `S : List Event` in `(t, x)` coordinates can be forward-closed under a nontrivial positive normalized rational boost (`0 < doppler a b`, `doppler a b ≠ 1`).
- **Comparison class:** all finite lists `S : List Event` (including lists with duplicate entries) satisfying `∀ e ∈ S, boostEvent a b e ∈ S`.
- **Cost / obstruction measure:** cardinality over `0 .. S.length` via constructive `List.Nodup` pigeonhole (`nodup_le_length_of_subset`): any nonzero event `e ≠ (0, 0)` has `uCoord e ≠ 0` or `vCoord e ≠ 0`, generating `S.length + 1` pairwise distinct iterates under multiplication by `k` or `k⁻¹`, which cannot all lie in a list of length `S.length`.

## 3. Claim Hygiene Summary

1. **What it supports:** inside Lean 4.33.0 core (`S0_lean_core_host`), for every normalized rational boost `(a, b)` with `0 < doppler a b` and `doppler a b ≠ 1`, every finite forward-closed event list `S : List Event` in `(t, x)` coordinates consists exclusively of `(0, 0)` (`finite_boost_closed_subset_origin`).
2. **What it does not support:** any obstruction to abstract finite poset automorphisms, any denial of distributional or rank-order boost invariance (addressed positively in `DER-15033`), or any claim about bounded infinite orbits (addressed in `DER-15031` via `(1, 1)`).
3. **The narrowest defensible claim:** no nonempty finite list of `(1+1)` rational events containing a nonzero point `(t, x) ≠ (0, 0)` can be forward-closed under `boostEvent a b` when `Normalized a b`, `0 < doppler a b`, and `doppler a b ≠ 1`.
4. **The next test needed:** separate forward box escape along `u ≠ 0` from bounded contracting null orbits (`u = 0`) and exact lattice denominator growth (`DER-15031`), then test statistical and exact distributional invariance (`DER-15032`, `DER-15033`).
