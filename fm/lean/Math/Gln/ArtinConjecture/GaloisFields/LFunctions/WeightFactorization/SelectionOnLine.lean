import Gln.ArtinConjecture.GaloisFields.Analysis.ContourShifts.CutoffContourIntegral
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.LineShift
set_option autoImplicit false
open MeasureTheory Complex Filter FourierTransform
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationLines
open ArtinGalois.AW

theorem inv_line {f : ℝ → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) (c : ℝ)
    (hli : Integrable fun t : ℝ => hat f (c + t * I)) (v : ℝ) :
    f v = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, exp (-((c : ℂ) + t * I) * v) * hat f (c + t * I) := by
  set g : ℝ → ℂ := fun ν => f ν * exp ((c : ℂ) * ν) with hg
  have hgc : Continuous g := by fun_prop
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hs.mul_right
  have hF : ∀ y : ℝ, 𝓕 g y = hat f (c + ((-2 * Real.pi) * y : ℝ) * I) := fun y => by
    rw [Real.fourier_real_eq_integral_exp_smul, hat]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hg, smul_eq_mul]
    rw [mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring
  have hne : -2 * Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
  have hFi : Integrable (𝓕 g) := by
    rw [show 𝓕 g = fun y : ℝ => hat f (c + ((-2 * Real.pi) * y : ℝ) * I) from funext hF]
    exact hli.comp_mul_left' hne
  have h := hgi.fourierInv_fourier_eq hFi (hgc.continuousAt (x := v))
  rw [Real.fourierInv_eq'] at h
  simp only [hF, smul_eq_mul] at h
  have e : ∫ y : ℝ, exp (((-2 * Real.pi * y * -v : ℝ) : ℂ) * I) * hat f (c + ((-2 * Real.pi) * y : ℝ) * I) = g v := by
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    congr 3
    push_cast
    ring
  have e2 := Measure.integral_comp_mul_left (fun t : ℝ => exp (-((t * v : ℝ) : ℂ) * I) * hat f (c + t * I)) (-2 * Real.pi)
  have e3 : g v = ((2 * Real.pi)⁻¹ : ℝ) • ∫ t : ℝ, exp (-((t * v : ℝ) : ℂ) * I) * hat f (c + t * I) := by
    rw [show (2 * Real.pi)⁻¹ = |(-2 * Real.pi)⁻¹| by simp [abs_of_pos Real.pi_pos], ← e2, ← e]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    congr 3
    push_cast
    ring
  calc f v = exp (-(c : ℂ) * v) * g v := by
        simp only [hg]
        rw [mul_left_comm, ← exp_add]
        simp
    _ = _ := by
      rw [e3, Complex.real_smul, mul_left_comm, ← integral_const_mul]
      congr 1
      · push_cast; rfl
      · refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        rw [← mul_assoc, ← exp_add]
        congr 2
        push_cast
        ring

theorem line_int {F : ℂ → ℂ} {c K : ℝ} (hF : Continuous fun t : ℝ => F (c + t * I))
    (hK : ∀ t : ℝ, ‖F (c + t * I)‖ ≤ K * (1 + ‖(c : ℂ) + t * I‖) ^ (-(2 : ℝ))) :
    Integrable fun t : ℝ => F (c + t * I) := by
  refine (integrable_inv_one_add_sq.const_mul K).mono' hF.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have ht : |t| ≤ ‖(c : ℂ) + t * I‖ := by simpa using abs_im_le_norm ((c : ℂ) + t * I)
  have hp : 0 < (1 + ‖(c : ℂ) + t * I‖) ^ 2 := by positivity
  have h1 : 1 + t ^ 2 ≤ (1 + ‖(c : ℂ) + t * I‖) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hr : (1 + ‖(c : ℂ) + t * I‖) ^ (-(2 : ℝ)) = ((1 + ‖(c : ℂ) + t * I‖) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  have h2 := hK t
  rw [hr] at h2
  have hK0 : 0 ≤ K := by
    by_contra hk
    have : K * ((1 + ‖(c : ℂ) + t * I‖) ^ 2)⁻¹ < 0 := mul_neg_of_neg_of_pos (not_le.1 hk) (inv_pos.2 hp)
    linarith [norm_nonneg (F (c + t * I))]
  exact h2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) hK0)

theorem verticalLine_inversion_smooth {ζ : ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (c : ℝ) :
    (Integrable fun t : ℝ => hat ζ (c + t * I)) ∧ ∀ ν : ℝ,
      ∫ t : ℝ, hat ζ ((c : ℂ) + t * I) * exp (-((ν : ℂ) * ((c : ℂ) + t * I))) = 2 * Real.pi * ζ ν := by
  obtain ⟨K, hK⟩ := ArtinGaloisProofs.A6Cut.decay' hζ hc 2 |c|
  have hcont : Continuous fun t : ℝ => hat ζ (c + t * I) :=
    (ArtinGaloisProofs.A6Cut.hat_diff hζ.continuous hc).continuous.comp (by fun_prop)
  have hi : Integrable fun t : ℝ => hat ζ (c + t * I) :=
    line_int hcont fun t => by
      have := hK ((c : ℂ) + t * I) (by simp)
      simpa using this
  refine ⟨hi, fun ν => ?_⟩
  have h := inv_line hζ.continuous hc c hi ν
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [h, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [mul_comm]
  congr 2
  ring_nf

theorem verticalLine_inversion_testFunction {H r : ℕ} {η : ℝ → ℂ} (hr : 2 ≤ r) (hT : ArtinGalois.HankelTransformContinuation.Test H r 1 η) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (Integrable fun t : ℝ => hat η (c + t * I)) ∧ ∀ m : ℝ,
      ∫ t : ℝ, hat η ((c : ℂ) + t * I) * exp (-((m : ℂ) * ((c : ℂ) + t * I))) = 2 * Real.pi * η m := by
  have hs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport η).trans hT.2.1)
  have hη : Continuous η := hT.1.continuous
  have hcont : Continuous fun t : ℝ => hat η (c + t * I) :=
    (ArtinGaloisProofs.DeterminantLineShift.hat_differentiable hη hs).continuous.comp (by fun_prop)
  have hi : Integrable fun t : ℝ => hat η (c + t * I) := by
    refine line_int (K := ArtinGaloisProofs.DeterminantLineShift.LineShiftDecayConstant H r) hcont fun t => ?_
    have hd := ArtinGaloisProofs.DeterminantLineShift.hat_decay hT ((c : ℂ) + t * I) (by simpa using h0) (by simpa using h1)
    set n := ‖(c : ℂ) + t * I‖
    have hp : 0 < (1 + n) := by positivity
    have hle : (1 + n) ^ 2 ≤ (1 + n) ^ r := pow_le_pow_right₀ (by linarith [norm_nonneg ((c : ℂ) + t * I)]) hr
    rw [Real.rpow_neg hp.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans hd
  refine ⟨hi, fun ν => ?_⟩
  have h := inv_line hη hs c hi ν
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [h, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [mul_comm]
  congr 2
  ring_nf

theorem integral_kk_mul_exp_vertical_line {c : ℝ} (hc : 0 < c) :
    (Integrable fun t : ℝ => kk (c + t * I)) ∧ ∀ a : ℝ,
      ∫ t : ℝ, kk ((c : ℂ) + t * I) * exp (-((a : ℂ) * ((c : ℂ) + t * I))) = 2 * Real.pi * (η₀ a : ℂ) := by
  obtain ⟨h1, G, hG, -, hk, hb⟩ := ArtinGalois.MeanValueTheory.cutInt_holds ArtinGalois.MeanValueTheory.cutKernelClaim_holds
  obtain ⟨K, hK⟩ := hb 2 c
  have hi : Integrable fun t : ℝ => kk (c + t * I) := by
    refine (ArtinGaloisProofs.A6Cut.line_integrable hG.continuous hc fun α hα => hK α hα).congr (ae_of_all _ fun t => ?_)
    exact (hk _ (by simpa using hc)).symm
  refine ⟨hi, fun a => ?_⟩
  have e := h1 (Real.exp (-a)) c (Real.exp_pos _) hc
  rw [Real.log_exp, neg_neg] at e
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [e, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [mul_comm, Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp]
  congr 1
  push_cast
  ring_nf

end ArtinGaloisProofs.WeightFactorizationLines
