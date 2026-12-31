import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanLocal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.RankTwo.UnipotentCurve

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.SphericalVectors

def BetaIntegrand (s : ℂ) (y t : ℝ) : ℂ := (t : ℂ) ^ (s - 1) * cexp (-(t : ℂ)) * cexp (-(t : ℂ) * (y : ℂ) ^ 2)

theorem innerT (s : ℂ) (hs : 0 < s.re) (y : ℝ) : ∫ t in Ioi (0 : ℝ), BetaIntegrand s y t = ((1 + y ^ 2 : ℝ) : ℂ) ^ (-s) * Gamma s := by
  have hp : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := (1 + y ^ 2 : ℝ)) hs hp
  have e : (1 / ((1 + y ^ 2 : ℝ) : ℂ)) ^ s = ((1 + y ^ 2 : ℝ) : ℂ) ^ (-s) := by
    rw [one_div, Complex.inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hp.le]; exact Real.pi_ne_zero.symm), cpow_neg]
  rw [← e, ← h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [BetaIntegrand]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem cpow_mul_cexp_neg_mul_cpow_half_eq (s : ℂ) (t : ℝ) (ht : 0 < t) : (t : ℂ) ^ (s - 1) * cexp (-(t : ℂ)) * ((Real.pi : ℂ) / t) ^ (1 / 2 : ℂ) =
    (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1 / 2 - 1)) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have e1 : ((Real.pi : ℂ) / t) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (t : ℂ) ^ (-(1 / 2) : ℂ) := by
    rw [div_eq_mul_inv, ← ofReal_inv, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (inv_nonneg.2 ht.le), ofReal_inv,
      Complex.inv_cpow _ _ (by rw [arg_ofReal_of_nonneg ht.le]; exact Real.pi_ne_zero.symm), cpow_neg]
  have e2 : (t : ℂ) ^ (s - 1 / 2 - 1) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(1 / 2) : ℂ) := by
    rw [← cpow_add _ _ ht0]; congr 1; ring
  rw [e1, e2, ofReal_exp, ofReal_neg]; ring

theorem innerY (s : ℂ) (t : ℝ) (ht : 0 < t) : ∫ y : ℝ, BetaIntegrand s y t = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1 / 2 - 1)) := by
  simp only [BetaIntegrand]
  rw [integral_const_mul, integral_gaussian_complex (b := (t : ℂ)) (by rw [ofReal_re]; exact ht)]
  exact cpow_mul_cexp_neg_mul_cpow_half_eq s t ht

theorem nrm (s : ℂ) (y t : ℝ) (ht : 0 < t) : ‖BetaIntegrand s y t‖ = t ^ (s.re - 1) * Real.exp (-t) * Real.exp (-t * y ^ 2) := by
  simp only [BetaIntegrand]
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, Complex.norm_exp]
  congr 2
  · have : (-(t : ℂ) * (y : ℂ) ^ 2) = ((-t * y ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]

theorem integral_norm_betaIntegrand (s : ℂ) (t : ℝ) (ht : 0 < t) : ∫ y : ℝ, ‖BetaIntegrand s y t‖ = Real.sqrt Real.pi * (Real.exp (-t) * t ^ (s.re - 1 / 2 - 1)) := by
  simp only [nrm s _ t ht]
  rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow t]
  have e2 : t ^ (s.re - 1 / 2 - 1) = t ^ (s.re - 1) / t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_sub ht]; congr 1; ring
  rw [e2]; ring

theorem fubini_integrable_beta_integrand_prod (s : ℂ) (hs : 1 / 2 < s.re) : Integrable (Function.uncurry (BetaIntegrand s)) ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm : Measurable (Function.uncurry (BetaIntegrand s)) := by
    unfold Function.uncurry BetaIntegrand
    fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : (0 : ℝ) < t := ht
    simp only [Function.uncurry, BetaIntegrand]
    exact (integrable_cexp_neg_mul_sq (b := (t : ℂ)) (by rw [ofReal_re]; exact ht')).const_mul _
  · have h := (Real.GammaIntegral_convergent (s := s.re - 1 / 2) (by linarith)).const_mul (Real.sqrt Real.pi)
    refine (integrable_congr ?_).1 h
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact (integral_norm_betaIntegrand s t ht).symm

theorem key (s : ℂ) (hs : 1 / 2 < s.re) : (∫ y : ℝ, ((1 + y ^ 2 : ℝ) : ℂ) ^ (-s)) * Gamma s = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Gamma (s - 1 / 2) := by
  have hs0 : 0 < s.re := by linarith
  rw [← integral_mul_const]
  simp only [← innerT s hs0]
  rw [integral_integral_swap (fubini_integrable_beta_integrand_prod s hs)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => innerY s t ht), integral_const_mul,
    Complex.Gamma_eq_integral (by simp; linarith), Complex.GammaIntegral]

theorem itg (s : ℂ) (hs : 1 / 2 < s.re) : Integrable (fun y : ℝ => ((1 + y ^ 2 : ℝ) : ℂ) ^ (-s)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * s.re) (by rw [Module.finrank_self]; push_cast; linarith)
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun y => ?_)
  rw [norm_cpow_eq_rpow_re_of_pos (by positivity), Real.norm_eq_abs, sq_abs]
  apply le_of_eq; congr 1; simp; ring

theorem main : St_beta := by
  intro μ z hμ hz
  rw [GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula.sd_vol μ hμ]
  have hs : 1 / 2 < ((z + 1) / 2).re := by
    have : ((z + 1) / 2).re = (z.re + 1) / 2 := by simp
    rw [this]; linarith
  have e : -(z + 1) / 2 = -((z + 1) / 2) := by ring
  rw [e]
  refine ⟨itg _ hs, ?_⟩
  have hk := key _ hs
  have hG : Gamma ((z + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Gammaℝ_def, Gammaℝ_def, eq_div_iff (mul_ne_zero (by rw [Ne, cpow_eq_zero_iff]; tauto) hG)]
  have e3 : (z + 1) / 2 - 1 / 2 = z / 2 := by ring
  rw [e3] at hk
  have e4 : (Real.pi : ℂ) ^ (-z / 2) = (Real.pi : ℂ) ^ (-(z + 1) / 2) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hpi]; congr 1; ring
  rw [e4]
  linear_combination (Real.pi : ℂ) ^ (-(z + 1) / 2) * hk

end GeneralLinearForms.Proofs₂.ArchimedeanBetaIntegral
