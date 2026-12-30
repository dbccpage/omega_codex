import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open Complex MeasureTheory Set
open scoped Classical

theorem ofReal_cpow_eq_exp_log_mul {x : ℝ} (hx : 0 < x) (w : ℂ) : (x : ℂ) ^ w = cexp (Real.log x * w) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]

theorem integrableOn_Ioi_iff_integrable_exp_smul (g : ℝ → ℂ) :
    IntegrableOn g (Ioi 0) ↔ Integrable (fun y => Real.exp y • g (Real.exp y)) := by
  rw [← Real.range_exp, ← image_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn, integrableOn_univ]
  simp only [Real.abs_exp]

theorem integral_Ioi_eq_integral_exp_smul (g : ℝ → ℂ) :
    ∫ x in Ioi 0, g x = ∫ y, Real.exp y • g (Real.exp y) := by
  rw [← Real.range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn, Measure.restrict_univ]
  simp only [Real.abs_exp]

theorem ofReal_exp_cpow (y : ℝ) (s : ℂ) : ((Real.exp y : ℝ) : ℂ) ^ s = cexp (s * y) := by
  rw [ofReal_cpow_eq_exp_log_mul (Real.exp_pos y), Real.log_exp, mul_comm]

theorem exp_smul_cpow_smul_eq (f : ℝ → ℂ) (s : ℂ) (y : ℝ) :
    Real.exp y • (((Real.exp y : ℝ) : ℂ) ^ (s - 1) • f (Real.exp y)) = cexp (s * y) * f (Real.exp y) := by
  rw [ofReal_exp_cpow, real_smul, smul_eq_mul, ← mul_assoc, ofReal_exp, ← Complex.exp_add]
  congr 2; ring

theorem mellinConvergent_iff_integrable_exp (f : ℝ → ℂ) (s : ℂ) :
    MellinConvergent f s ↔ Integrable (fun y : ℝ => cexp (s * y) * f (Real.exp y)) := by
  rw [MellinConvergent, integrableOn_Ioi_iff_integrable_exp_smul]
  simp only [exp_smul_cpow_smul_eq]

theorem mellin_eq_integral_exp (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ y : ℝ, cexp (s * y) * f (Real.exp y) := by
  rw [mellin, integral_Ioi_eq_integral_exp_smul]
  simp only [exp_smul_cpow_smul_eq]

theorem mellinConvergent_exp_neg (z : ℂ) (hz : 0 < z.re) : MellinConvergent (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) z := by
  have := Complex.GammaIntegral_convergent hz
  unfold MellinConvergent
  simpa only [smul_eq_mul, mul_comm] using this

def gammaIntegrand (z : ℂ) (b : ℝ) (u : ℝ) : ℂ := cexp (z * u) * (Real.exp (-(b * Real.exp (2 * u))) : ℝ)

theorem gammaIntegrand_eq (z : ℂ) (b : ℝ) : gammaIntegrand z b = fun u : ℝ =>
    (fun y : ℝ => cexp (z / 2 * y) * (fun t : ℝ => ((Real.exp (-(b * t)) : ℝ) : ℂ)) (Real.exp y)) (2 * u) := by
  funext u
  simp only [gammaIntegrand]
  congr 2; push_cast; ring

theorem integrable_gammaIntegrand (z : ℂ) (hz : 0 < z.re) (b : ℝ) (hb : 0 < b) : Integrable (gammaIntegrand z b) := by
  rw [gammaIntegrand_eq]
  refine Integrable.comp_mul_left' (g := fun y : ℝ => cexp (z / 2 * y) * (fun t : ℝ => ((Real.exp (-(b * t)) : ℝ) : ℂ)) (Real.exp y)) ?_ two_ne_zero
  refine (mellinConvergent_iff_integrable_exp (fun t : ℝ => ((Real.exp (-(b * t)) : ℝ) : ℂ)) _).1 ?_
  exact (MellinConvergent.comp_mul_left (f := fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) hb).2
    (mellinConvergent_exp_neg _ (by simpa using hz))

theorem integral_gammaIntegrand (z : ℂ) (hz : 0 < z.re) (b : ℝ) (hb : 0 < b) :
    ∫ u, gammaIntegrand z b u = 1 / 2 * ((b : ℂ) ^ (-(z / 2)) * Gamma (z / 2)) := by
  rw [gammaIntegrand_eq, Measure.integral_comp_mul_left (fun y : ℝ => cexp (z / 2 * y) * (fun t : ℝ => ((Real.exp (-(b * t)) : ℝ) : ℂ)) (Real.exp y)) 2,
    ← mellin_eq_integral_exp (fun t : ℝ => ((Real.exp (-(b * t)) : ℝ) : ℂ)), mellin_comp_mul_left (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) _ hb, ← GammaIntegral_eq_mellin,
    ← Gamma_eq_integral (by simpa using hz)]
  rw [real_smul, smul_eq_mul]
  congr 1
  rw [abs_of_pos (by norm_num)]; push_cast; ring

end AnalyticNumberTheory
