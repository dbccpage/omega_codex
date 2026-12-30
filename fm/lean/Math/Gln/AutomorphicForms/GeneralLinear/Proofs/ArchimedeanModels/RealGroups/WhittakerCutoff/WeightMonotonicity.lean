import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.MellinFactorisation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RealWhittakerCutoff
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem differentiable_prod_inv_Gamma (g : ℂ → ℂ) (hg : Differentiable ℂ g) (p : Multiset ℂ) : Differentiable ℂ fun s => (p.map fun z => (Gamma (g s + z))⁻¹).prod := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons a p ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (differentiable_one_div_Gamma.comp (hg.add_const a)).mul ih

theorem differentiable_gammaFactor (p p' : Multiset ℂ) : Differentiable ℂ fun s => ReciprocalGammaProduct 𝕜 l p p' (0, s) := by
  unfold ReciprocalGammaProduct
  refine (differentiable_prod_inv_Gamma (fun s => rA 𝕜 (0, s) + (l : ℂ) / 2) (by simp only [rA, Int.cast_zero]; fun_prop) p).mul ?_
  split_ifs
  · exact differentiable_const _
  · exact differentiable_prod_inv_Gamma (fun s => rB 𝕜 (0, s) + (l : ℂ) / 2) (by simp only [rB, Int.cast_zero]; fun_prop) p'

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem mono (μ : Measure 𝕜) {n : ℕ} (κ : GL (Fin n) 𝕜 → ℂ) (hκ : Measurable κ) (r r' : ℕ) (h : r ≤ r') (hi : IGc μ fun x => κ x * (ArchimedeanParameters.bn x ^ r' : ℝ)) :
    IGc μ fun x => κ x * (ArchimedeanParameters.bn x ^ r : ℝ) := by
  refine WhittakerCutoffContinuation.groupIntegrable_mono μ 1 (hκ.mul (measurable_ofReal.comp (WhittakerCutoffContinuation.groupNorm_continuous.measurable.pow_const r))) (fun y => ?_) hi
  have h1 := WhittakerCutoffContinuation.groupNorm_ge_one y
  rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 h) (norm_nonneg _)

end GeneralLinearForms.Proofs₂.RealWhittakerCutoff
