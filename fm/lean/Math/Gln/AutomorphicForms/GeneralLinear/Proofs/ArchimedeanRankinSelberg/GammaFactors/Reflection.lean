import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.GammaReflection

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorReflection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem refl (w : ℂ) : (Gammaℂ w)⁻¹ * (Gammaℂ (1 - w))⁻¹ = Complex.sin (Real.pi * w) / 2 := by
  have h2 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : (2 * (Real.pi : ℂ)) ^ (-w) * (2 * (Real.pi : ℂ)) ^ (-(1 - w)) = (2 * (Real.pi : ℂ))⁻¹ := by
    rw [← Complex.cpow_add _ _ h2, ← Complex.cpow_neg_one]; congr 1; ring
  have e2 : Gammaℂ w * Gammaℂ (1 - w) = 2 / Complex.sin (Real.pi * w) := by
    rw [Gammaℂ_def, Gammaℂ_def]
    calc 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * (2 * (2 * (Real.pi : ℂ)) ^ (-(1 - w)) * Complex.Gamma (1 - w))
        = 4 * ((2 * (Real.pi : ℂ)) ^ (-w) * (2 * (Real.pi : ℂ)) ^ (-(1 - w))) * (Complex.Gamma w * Complex.Gamma (1 - w)) := by ring
      _ = 2 / Complex.sin (Real.pi * w) := by
        rw [e1, Complex.Gamma_mul_Gamma_one_sub]; field_simp; ring
  rw [← mul_inv, e2, inv_div]

theorem main : St_gr := by
  intro S k
  have a1 : 1 - S - (k : ℂ) / 2 = 1 - (S + (k : ℂ) / 2) := by ring
  have a2 : 1 - S + (k : ℂ) / 2 = 1 - (S - (k : ℂ) / 2) := by ring
  rw [a1, a2, refl, refl]
  have : (Real.pi : ℂ) * (S + (k : ℂ) / 2) = Real.pi * (S - (k : ℂ) / 2) + k * Real.pi := by ring
  have hc : Complex.cos ((k : ℂ) * Real.pi) = (-1) ^ k := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (Real.cos_int_mul_pi k)
    simpa using h
  rw [this, Complex.sin_add, Complex.sin_int_mul_pi, hc]; ring

end GeneralLinearForms.Proofs₂.GammaFactorReflection
