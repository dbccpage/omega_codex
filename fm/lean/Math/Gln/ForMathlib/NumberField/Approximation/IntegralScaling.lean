import Gln.ForMathlib.NumberField.Approximation.Strong
later_mathlib

open Real IsDedekindDomain

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [HasBasesInIntervals K] {ι : Type*} [Finite ι]

theorem exists_abs_pow_mul_le {N : ℕ} (hN : N ≠ 0) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) {x : ι → K} (power : ∀ v ∉ S,
      (N : ℝ)⁻¹ * log (⨆ i, (Place.finite v).abs (x i)) ∈ (Place.finite v).valueGroup) {B : ℝ}
    (hB : absLogHeight x + N * (truncatedCount S + logDegreeRootDiscr K) ≤ B) :
    ∃ c : K, c ≠ 0 ∧ ∀ i (w : Place K), w.abs (c ^ N * x i) ≤ exp (w.arch * B) := by
  let r (w : Place K) := (N : ℝ)⁻¹ * (w.arch * B - log (⨆ i, w.abs (x i)))
  have average : truncatedCount S + logDegreeRootDiscr K ≤ placeAverage r := by
    rwa [placeAverage_const_mul, placeAverage_sub, placeAverage_arch_mul,
      ← absLogHeight_eq_placeAverage, le_inv_mul_iff₀ (by positivity), le_sub_iff_add_le']
  obtain ⟨c, hc, size⟩ :=
    exists_ne_zero_abs_le_of_truncatedCount_le hS (by simpa [r] using power) average
  refine ⟨c, hc, fun i w ↦ ?_⟩
  grw [map_mul, map_pow, size, w.abs_le_exp_log_iSup x i, ← exp_nat_mul, ← exp_add,
    mul_inv_cancel_left₀ (by positivity), sub_add_cancel]

theorem exists_integral_house_le (x : ι → K) :
    ∃ (c : K) (y : ι → 𝓞 K), c ≠ 0 ∧ ∀ i, (y i : K) = c * x i ∧
      house (y i : K) ≤ exp (absLogHeight x + logDegreeRootDiscr K) := by
  let B := absLogHeight x + logDegreeRootDiscr K
  obtain ⟨c, hc, abs_le⟩ : ∃ c : K, c ≠ 0 ∧ ∀ i (w : Place K), w.abs (c * x i) ≤
      exp (w.arch * B) := by
    simpa using exists_abs_pow_mul_le one_ne_zero Set.finite_empty (x := x) (by simp) (by simp [B])
  have house_le (i : ι) : house (c * x i) ≤ exp B :=
    house_le_iff_forall_infinitePlace.2 fun w ↦ by simpa using abs_le i (.infinite w)
  exact ⟨c, fun i ↦ ⟨c * x i, isIntegral_of_abs_le (abs_le i)⟩, hc, fun i ↦ ⟨rfl, house_le i⟩⟩

end NumberField
