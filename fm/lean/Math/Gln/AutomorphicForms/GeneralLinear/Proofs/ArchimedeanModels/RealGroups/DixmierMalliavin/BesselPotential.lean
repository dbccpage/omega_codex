import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FundamentalSolution

open MeasureTheory Complex FourierTransform SchwartzMap
open scoped Laplacian LineDeriv

noncomputable section
namespace GeneralLinearForms.Proofs₂.DixmierMalliavinEuclidean

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def OneSubLaplacian (Θ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := Θ - Δ Θ

theorem four_L (Θ : 𝓢(E, ℂ)) (ξ : E) : 𝓕 (OneSubLaplacian Θ) ξ = ((1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 Θ ξ := by
  have hg : (fun x : E => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  unfold OneSubLaplacian
  rw [laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply, sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
    FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq]
  simp only [add_apply, neg_apply, smul_apply, smulLeftCLM_apply_apply hg]
  simp only [real_smul]
  push_cast
  ring

theorem at_zero (Ψ : 𝓢(E, ℂ)) : Ψ 0 = ∫ ξ, 𝓕 Ψ ξ := by
  have h : 𝓕⁻ (𝓕 Ψ) = Ψ := FourierTransform.fourierInv_fourier_eq Ψ
  conv_lhs => rw [← h]
  rw [fourierInv_coe, Real.fourierInv_eq']
  simp

def pk (m : ℕ) (ξ : E) : ℂ := (((1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ m)⁻¹ : ℝ)

theorem four_iter (Ψ : 𝓢(E, ℂ)) (m : ℕ) (ξ : E) : 𝓕 Ψ ξ = pk m ξ * 𝓕 (OneSubLaplacian^[m] Ψ) ξ := by
  induction m with
  | zero => simp [pk]
  | succ m ih =>
    rw [Function.iterate_succ_apply', four_L, ih]
    have h : (0 : ℝ) < 1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by positivity
    have h' : ((1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h.ne'
    simp only [pk, ofReal_inv, ofReal_pow]
    set z : ℂ := ((1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) with hz
    rw [pow_succ, mul_inv, mul_assoc (z ^ m)⁻¹, ← mul_assoc z⁻¹, inv_mul_cancel₀ h', one_mul]

theorem continuous_besselSymbol (m : ℕ) : Continuous (pk m : E → ℂ) := by
  unfold pk
  refine continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun ξ => ?_)
  positivity

theorem norm_pow_mul_norm_pk_le (m n : ℕ) (v : E) : ‖v‖ ^ n * ‖pk m v‖ ≤ (1 + ‖v‖ ^ 2) ^ (-((2 * m : ℝ) - n) / 2) := by
  have hs : (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hs0 : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by linarith
  have h1 : ‖v‖ ^ n ≤ (1 + ‖v‖ ^ 2) ^ ((n : ℝ) / 2) := by
    have e : ‖v‖ ^ n = (‖v‖ ^ 2) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast (‖v‖) 2, ← Real.rpow_mul (norm_nonneg v), ← Real.rpow_natCast (‖v‖) n]
      congr 1; push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : ‖pk m v‖ ≤ (1 + ‖v‖ ^ 2) ^ (-(m : ℝ)) := by
    unfold pk
    rw [norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_neg hs0.le, Real.rpow_natCast]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hs0.le ?_ m)
    nlinarith [sq_nonneg ‖v‖]
  calc ‖v‖ ^ n * ‖pk m v‖ ≤ (1 + ‖v‖ ^ 2) ^ ((n : ℝ) / 2) * (1 + ‖v‖ ^ 2) ^ (-(m : ℝ)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (1 + ‖v‖ ^ 2) ^ (-((2 * m : ℝ) - n) / 2) := by
        rw [← Real.rpow_add hs0]; congr 1; ring

theorem integrable_norm_pow_mul_norm_pk (m n : ℕ) (h : Module.finrank ℝ E + n < 2 * m) : Integrable (fun v : E => ‖v‖ ^ n * ‖pk m v‖) := by
  have h' : (Module.finrank ℝ E : ℝ) < (2 * m : ℝ) - n := by
    have : ((Module.finrank ℝ E + n : ℕ) : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_lt.2 h
    push_cast at this; linarith
  refine (integrable_rpow_neg_one_add_norm_sq (μ := volume) h').mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact ((continuous_norm.pow n).mul (continuous_besselSymbol m).norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact norm_pow_mul_norm_pk_le m n v

theorem flip (m : ℕ) (h : Module.finrank ℝ E < 2 * m) (Θ : 𝓢(E, ℂ)) : ∫ ξ, pk m ξ * 𝓕 Θ ξ = ∫ y, 𝓕 (pk m : E → ℂ) y * Θ y := by
  have hp : Integrable (pk m : E → ℂ) := by
    have := integrable_norm_pow_mul_norm_pk (E := E) m 0 (by simpa using h)
    simp only [pow_zero, one_mul] at this
    exact (integrable_norm_iff (continuous_besselSymbol m).aestronglyMeasurable).1 this
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E) Real.continuous_fourierChar continuous_inner hp (Θ.integrable (μ := volume))
  rw [fourier_coe]
  simpa using! this.symm

theorem euclid (m : ℕ) (h : Module.finrank ℝ E < 2 * m) (Ψ : 𝓢(E, ℂ)) : Ψ 0 = ∫ y, 𝓕 (pk m : E → ℂ) y * (OneSubLaplacian^[m] Ψ) y := by
  rw [at_zero, ← flip m h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => four_iter Ψ m ξ)

theorem G_smooth (m N : ℕ) (h : Module.finrank ℝ E + N < 2 * m) : ContDiff ℝ N (𝓕 (pk m : E → ℂ)) := by
  refine Real.contDiff_fourier (N := N) fun n hn => integrable_norm_pow_mul_norm_pk m n ?_
  have : n ≤ N := by exact_mod_cast hn
  omega

end GeneralLinearForms.Proofs₂.DixmierMalliavinEuclidean
