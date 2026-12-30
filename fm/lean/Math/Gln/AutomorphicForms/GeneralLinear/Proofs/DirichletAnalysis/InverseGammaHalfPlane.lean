import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Complex Set Metric
open scoped NNReal ENNReal Topology Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.InverseGammaBound₂

theorem sin_le (w : ℂ) : ‖sin w‖ ≤ Real.exp ‖w‖ := by
  have h1 : ‖exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [norm_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_re_le_norm _).trans (by simp)))
  have h2 : ‖exp (w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [norm_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_re_le_norm _).trans (by simp)))
  show ‖(exp (-w * I) - exp (w * I)) * I / 2‖ ≤ _
  calc ‖(exp (-w * I) - exp (w * I)) * I / 2‖ = ‖exp (-w * I) - exp (w * I)‖ / 2 := by
        simp
    _ ≤ (‖exp (-w * I)‖ + ‖exp (w * I)‖) / 2 := by gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr
    _ = Real.exp ‖w‖ := by ring

theorem gam_norm (w : ℂ) : ‖Gamma w‖ = π ^ w.re * ‖Gammaℝ (2 * w)‖ := by
  have hG : Gammaℝ (2 * w) = ((π : ℂ) ^ w)⁻¹ * Gamma w := by
    simp only [Gammaℝ]
    rw [show -(2 * w) / 2 = -w by ring, show 2 * w / 2 = w by ring, cpow_neg]
  have hp : 0 < π ^ w.re := Real.rpow_pos_of_pos Real.pi_pos _
  rw [hG, norm_mul, norm_inv, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  field_simp

theorem left (C0 : ℝ) (h : ∀ s : ℂ, 1 ≤ s.re → ‖Gammaℝ s‖ ≤ Real.exp (C0 * (1 + s.re) ^ 2)) :
    ∀ z : ℂ, z.re ≤ 1 / 2 → ‖(Gamma z)⁻¹‖ ≤ Real.exp ((9 * max C0 0 + 3 + π) * (1 + ‖z‖) ^ 2) := by
  intro z hz
  by_cases h0 : Gamma z = 0
  · rw [h0, inv_zero, norm_zero]; positivity
  set w := 1 - z with hwdef
  have hwre : w.re = 1 - z.re := by simp [hwdef]
  have hGw : Gamma w ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [hwre]; linarith)
  have hrefl : Gamma z * Gamma w = π / sin (π * z) := Gamma_mul_Gamma_one_sub z
  have hsin : sin (π * z) ≠ 0 := by
    intro hs; rw [hs, div_zero] at hrefl; exact mul_ne_zero h0 hGw hrefl
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : (Gamma z)⁻¹ = Gamma w * sin (π * z) / π := by
    have e : Gamma w = π / sin (π * z) / Gamma z := by rw [← hrefl]; field_simp
    rw [e]; field_simp
  have hz0 := abs_re_le_norm z
  have hA : 0 ≤ max C0 0 := le_max_right _ _
  have hx : 0 ≤ ‖z‖ := norm_nonneg z
  have b1 : ‖Gammaℝ (2 * w)‖ ≤ Real.exp (max C0 0 * (9 * (1 + ‖z‖) ^ 2)) := by
    have hre : (2 * w).re = 2 - 2 * z.re := by simp [hwdef]; ring
    refine (h _ (by rw [hre]; linarith)).trans (Real.exp_le_exp.mpr ?_)
    rw [hre]
    have q0 : 0 ≤ (1 + (2 - 2 * z.re)) := by linarith
    have q1 : (1 + (2 - 2 * z.re)) ^ 2 ≤ 9 * (1 + ‖z‖) ^ 2 := by
      have : 1 + (2 - 2 * z.re) ≤ 3 * (1 + ‖z‖) := by linarith [neg_abs_le z.re]
      nlinarith
    calc C0 * (1 + (2 - 2 * z.re)) ^ 2 ≤ max C0 0 * (1 + (2 - 2 * z.re)) ^ 2 := by
          gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  have b2 : π ^ w.re ≤ Real.exp (3 * (1 + ‖z‖)) := by
    rw [Real.rpow_def_of_pos Real.pi_pos]
    refine Real.exp_le_exp.mpr ?_
    have l1 : Real.log π ≤ 3 := by
      have := Real.log_le_sub_one_of_pos Real.pi_pos; linarith [Real.pi_lt_four]
    have l0 : 0 ≤ w.re := by rw [hwre]; linarith
    have l2 : w.re ≤ 1 + ‖z‖ := by rw [hwre]; linarith [neg_abs_le z.re]
    nlinarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ π)]
  have b3 : ‖sin (π * z)‖ ≤ Real.exp (π * ‖z‖) := by
    refine (sin_le _).trans (le_of_eq ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hnpi : ‖(π : ℂ)‖ = π := by rw [norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hinv, norm_div, norm_mul, gam_norm, hnpi]
  have hpi1 : 1 ≤ π := by linarith [Real.pi_gt_three]
  calc π ^ w.re * ‖Gammaℝ (2 * w)‖ * ‖sin (π * z)‖ / π
      ≤ π ^ w.re * ‖Gammaℝ (2 * w)‖ * ‖sin (π * z)‖ := div_le_self (by positivity) hpi1
    _ ≤ Real.exp (3 * (1 + ‖z‖)) * Real.exp (max C0 0 * (9 * (1 + ‖z‖) ^ 2)) * Real.exp (π * ‖z‖) := by
        gcongr
    _ = Real.exp (3 * (1 + ‖z‖) + max C0 0 * (9 * (1 + ‖z‖) ^ 2) + π * ‖z‖) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have u1 : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith
        have u2 : ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith
        nlinarith [Real.pi_pos]

end GeneralLinearForms.Proofs₂.InverseGammaBound₂
