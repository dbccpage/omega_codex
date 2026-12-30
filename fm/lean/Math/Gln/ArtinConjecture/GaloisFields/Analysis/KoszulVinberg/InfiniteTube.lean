import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.InteriorBound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.KoecherVinbergBoundaryBlowup
open Filter Topology Metric Set MeasureTheory ENNReal

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma exp_le_bracket {r : ℝ} (hr : 0 < r) (N : ℝ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(r * t)) ≤ (min (r / N) 1 ^ N)⁻¹ * (1 + t) ^ (-N) := by
  have hb : 0 < min (r / N) 1 := lt_min (div_pos hr hN) one_pos
  have h1 : min (r / N) 1 * (1 + t) ≤ Real.exp (r / N * t) := by
    have : min (r / N) 1 * (1 + t) ≤ 1 + r / N * t := by
      have hb1 : min (r / N) 1 ≤ 1 := min_le_right _ _
      have hb2 : min (r / N) 1 ≤ r / N := min_le_left _ _
      nlinarith
    linarith [Real.add_one_le_exp (r / N * t)]
  have h2 : (min (r / N) 1 * (1 + t)) ^ N ≤ Real.exp (r / N * t) ^ N :=
    Real.rpow_le_rpow (by positivity) h1 hN.le
  rw [← Real.exp_mul, Real.mul_rpow hb.le (by linarith)] at h2
  have h3 : r / N * t * N = r * t := by field_simp
  rw [h3] at h2
  have hpos : 0 < min (r / N) 1 ^ N * (1 + t) ^ N := by positivity
  rw [Real.rpow_neg (by linarith), ← mul_inv, Real.exp_neg]
  exact inv_anti₀ hpos h2

lemma lintegral_exp_norm_lt_top (μ : Measure F) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(r * ‖y‖))) ∂μ < ⊤ := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Module.finrank ℝ F : ℝ) + 1 := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNdef]; positivity
  have hC : 0 ≤ (min (r / N) 1 ^ N)⁻¹ := by
    have : 0 < min (r / N) 1 := lt_min (div_pos hr hN) one_pos
    positivity
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-(r * ‖y‖))) ∂μ
      ≤ ∫⁻ y, ENNReal.ofReal ((min (r / N) 1 ^ N)⁻¹) * ENNReal.ofReal ((1 + ‖y‖) ^ (-N)) ∂μ := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (exp_le_bracket hr N hN _ (norm_nonneg y))
    _ = ENNReal.ofReal ((min (r / N) 1 ^ N)⁻¹) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-N)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (finite_integral_one_add_norm (by rw [hNdef]; linarith))

lemma tube_infinite (μ : Measure F) [μ.IsAddHaarMeasure] (y₁ v : F) (hv : v ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) : μ (⋃ k : ℕ, ball (y₁ + ((k : ℝ) * (2 * ρ / ‖v‖)) • v) ρ) = ⊤ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [measure_iUnion ?_ (fun _ => measurableSet_ball)]
  · simp_rw [Measure.addHaar_ball_center μ]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (measure_ball_pos μ (0 : F) hρ).ne'
  · intro k l hkl
    simp only [Function.onFun]
    refine Metric.ball_disjoint_ball ?_
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_mul, abs_mul,
      abs_of_pos (div_pos (by linarith) hn), mul_assoc, div_mul_cancel₀ _ hn.ne']
    have hz : ((k : ℤ) - l) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkl)
    have h1 : (1 : ℝ) ≤ |(((k : ℤ) - l : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    have h2 : ((k : ℝ) - l) = (((k : ℤ) - l : ℤ) : ℝ) := by push_cast; ring
    rw [h2]
    nlinarith

lemma lintegral_top_of_tube (μ : Measure F) {D T : Set F} {g : F → ℝ≥0∞} {m : ℝ≥0∞}
    (hm : m ≠ 0) (hT : MeasurableSet T) (hTD : T ⊆ D) (hg : ∀ y ∈ T, m ≤ g y) (hTv : μ T = ⊤) :
    ∫⁻ y in D, g y ∂μ = ⊤ := by
  apply eq_top_iff.mpr
  calc (⊤ : ℝ≥0∞) = m * μ T := by rw [hTv, ENNReal.mul_top hm]
    _ = ∫⁻ _ in T, m ∂μ := (setLIntegral_const T m).symm
    _ ≤ ∫⁻ y in T, g y ∂μ := setLIntegral_mono' hT hg
    _ ≤ ∫⁻ y in D, g y ∂μ := lintegral_mono_set hTD

end ArtinGaloisProofs.KoecherVinbergBoundaryBlowup
