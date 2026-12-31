import Mathlib

open MeasureTheory Set Complex
open scoped Real

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GaussianMomentIntegrals

theorem cp (y : ℝ) (hy : 0 < y) (w : ℂ) : (y : ℂ) ^ w = cexp (Real.log y * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le]

theorem intF (z : ℂ) (hz : -1 < z.re) :
    IntegrableOn (fun x : ℝ => cexp (z * Real.log x) * (Real.exp (-π * x ^ 2) : ℂ)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos hz) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
    refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.mul continuousOn_const ?_)
    exact Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.rpow_def_of_pos hx0]
    simp [mul_comm]

theorem gam_half (s : ℂ) (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), cexp ((s - 1) * Real.log t) * (Real.exp (-π * t ^ 2) : ℂ) = Gammaℝ s / 2 := by
  have hπ := Real.pi_pos
  have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have hs2 : 0 < (s / 2).re := by
    have : (s / 2).re = s.re / 2 := by simp
    rw [this]; linarith
  have h1 : Complex.Gamma (s / 2) = ∫ x in Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s / 2 - 1) := by
    rw [Complex.Gamma_eq_integral hs2]; rfl
  have h2 := integral_comp_mul_left_Ioi (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s / 2 - 1)) 0 hπ
  rw [mul_zero] at h2
  have h3 := integral_comp_rpow_Ioi_of_pos (g := fun x : ℝ => ((Real.exp (-(π * x)) : ℝ) : ℂ) * ((π * x : ℝ) : ℂ) ^ (s / 2 - 1))
    (p := 2) two_pos
  have h4 : ∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
      (((Real.exp (-(π * x ^ (2 : ℝ))) : ℝ) : ℂ) * ((π * x ^ (2 : ℝ) : ℝ) : ℂ) ^ (s / 2 - 1)) =
      (2 * (π : ℂ) ^ (s / 2 - 1)) * ∫ t in Ioi (0 : ℝ), cexp ((s - 1) * Real.log t) * (Real.exp (-π * t ^ 2) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hl : Real.log (π * x ^ 2) = Real.log π + 2 * Real.log x := by
      rw [Real.log_mul hπ.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hxe : (x : ℂ) = cexp (Real.log x) := by rw [← Complex.ofReal_exp, Real.exp_log hx0]
    have key : (x : ℂ) * cexp (((Real.log π : ℂ) + 2 * (Real.log x : ℂ)) * (s / 2 - 1)) =
        cexp ((Real.log π : ℂ) * (s / 2 - 1)) * cexp ((s - 1) * (Real.log x : ℂ)) := by
      rw [hxe, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have e1 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    have e2 : x ^ (2 : ℝ) = x ^ 2 := by norm_num
    rw [e1, e2, cp (π * x ^ 2) (by positivity), cp π hπ, hl, Complex.real_smul, neg_mul]
    push_cast
    linear_combination (2 * cexp (-(↑π * ↑x ^ 2))) * key
  rw [h3, h2, ← h1] at h4
  rw [Gammaℝ_def]
  have hc : (π : ℂ) ^ (s / 2 - 1) = (π : ℂ) ^ (s / 2) / π := by
    rw [Complex.cpow_sub _ _ hπ0, Complex.cpow_one]
  have hn : (π : ℂ) ^ (-s / 2) = ((π : ℂ) ^ (s / 2))⁻¹ := by rw [neg_div, Complex.cpow_neg]
  have hp0 : (π : ℂ) ^ (s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hπ0)
  rw [hc, Complex.real_smul] at h4
  rw [hn]
  rw [Complex.ofReal_inv] at h4
  field_simp at h4
  rw [h4]
  field_simp

end GeneralLinearForms.GodementJacquet.GaussianMomentIntegrals
