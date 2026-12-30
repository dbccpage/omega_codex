import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace Science.LargeSieve.Quadratic

open MeasureTheory Complex in
theorem norm_Gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  simp

end Science.LargeSieve.Quadratic
