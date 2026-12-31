import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CauchyIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open Set

theorem pi_cpow_half_eq_sqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl

theorem exp_sq_div_eq_integral_Ioi (w : ℂ) (hw : 0 < w.re) : Complex.exp (w ^ 2) / w = ∫ t in Ioi (0 : ℝ), Complex.exp (w ^ 2 - t * w) := by
  have h := integral_exp_mul_complex_Ioi (a := -w) (by simpa using hw) 0
  have e : (fun t : ℝ => Complex.exp (w ^ 2 - t * w)) = fun t : ℝ => Complex.exp (w ^ 2) * Complex.exp (-w * t) := by
    funext t; rw [← Complex.exp_add]; congr 1; ring
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
  rw [e, integral_const_mul, h]
  simp
  field_simp

theorem integral_exp_sq_sub_mul_vertical (u t : ℝ) : ∫ y : ℝ, Complex.exp (((u : ℂ) + y * I) ^ 2 - t * ((u : ℂ) + y * I)) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 4) := by
  have q := integral_cexp_quadratic (b := -1) (by simp) (I * (2 * u - t)) ((u : ℂ) ^ 2 - t * u)
  have e : (fun y : ℝ => Complex.exp (((u : ℂ) + y * I) ^ 2 - t * ((u : ℂ) + y * I))) = fun y : ℝ => Complex.exp (-1 * (y : ℂ) ^ 2 + I * (2 * u - t) * y + ((u : ℂ) ^ 2 - t * u)) := by
    funext y; congr 1
    have : I ^ 2 = -1 := Complex.I_sq
    linear_combination ((y : ℂ) ^ 2) * this
  rw [e, q]
  congr 1
  · congr 1; simp
  · congr 1
    have : I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination ((2 * (u : ℂ) - t) ^ 2) * this

theorem integral_Ioi_exp_neg_sq_div_four : ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 4) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
  have h := integral_gaussian_Ioi (1 / 4)
  have e : (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 4)) = fun t : ℝ => ((Real.exp (-(1 / 4) * t ^ 2) : ℝ) : ℂ) := by
    funext t; push_cast; congr 1; ring
  rw [e, integral_complex_ofReal, h]
  congr 1
  have : Real.pi / (1 / 4) = 2 ^ 2 * Real.pi := by ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring

theorem intg (u : ℝ) (hu : 0 < u) : Integrable (Function.uncurry fun (y t : ℝ) => Complex.exp (((u : ℂ) + y * I) ^ 2 - t * ((u : ℂ) + y * I))) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have g1 : Integrable (fun y : ℝ => Real.exp (u ^ 2) * Real.exp (-1 * y ^ 2)) := (integrable_exp_neg_mul_sq one_pos).const_mul _
  have g2 : Integrable (fun t : ℝ => Real.exp (-u * t)) (volume.restrict (Ioi (0 : ℝ))) := exp_neg_integrableOn_Ioi 0 hu
  refine Integrable.mono' (g1.mul_prod g2) ?_ (Filter.Eventually.of_forall fun p => ?_)
  · have : Continuous (Function.uncurry fun (y t : ℝ) => Complex.exp (((u : ℂ) + y * I) ^ 2 - t * ((u : ℂ) + y * I))) := by
      unfold Function.uncurry; fun_prop
    exact this.aestronglyMeasurable
  · simp only [Function.uncurry]
    rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
    apply le_of_eq; congr 1
    simp [sq, Complex.mul_re]; ring

theorem phi_pos (u : ℝ) (hu : 0 < u) : ∫ y : ℝ, Complex.exp (((u : ℂ) + y * I) ^ 2) / ((u : ℂ) + y * I) = Real.pi := by
  have e : (fun y : ℝ => Complex.exp (((u : ℂ) + y * I) ^ 2) / ((u : ℂ) + y * I)) = fun y : ℝ => ∫ t in Ioi (0 : ℝ), Complex.exp (((u : ℂ) + y * I) ^ 2 - t * ((u : ℂ) + y * I)) := by
    funext y; exact exp_sq_div_eq_integral_Ioi _ (by simpa using hu)
  rw [e, integral_integral_swap (intg u hu)]
  simp only [integral_exp_sq_sub_mul_vertical]
  rw [integral_const_mul, integral_Ioi_exp_neg_sq_div_four, pi_cpow_half_eq_sqrt, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]

theorem phi_neg (u : ℝ) (hu : u < 0) : ∫ y : ℝ, Complex.exp (((u : ℂ) + y * I) ^ 2) / ((u : ℂ) + y * I) = -Real.pi := by
  have h := phi_pos (-u) (by linarith)
  rw [← integral_neg_eq_self] at h
  rw [← h, ← integral_neg]
  congr 1; funext y
  have e : (((-u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) = -((u : ℂ) + y * I) := by push_cast; ring
  rw [e, neg_sq, div_neg, neg_neg]

end GeneralLinearForms.Proofs₂.CauchyIntegralFormula
