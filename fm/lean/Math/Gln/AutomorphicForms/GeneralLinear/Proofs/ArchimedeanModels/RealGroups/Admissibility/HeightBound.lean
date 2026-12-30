import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GodementBound
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelFubini

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityHeightBound
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.RealCapelliEigenvalues

theorem main : ArchimedeanWhittakerIntegrals.St_hg → BumpOperatorApproximatesScalar := by
  intro hg 𝕜 _ _ _ μ n β hμ hβ
  have := hμ
  obtain ⟨ν, hν, -, -, h⟩ := hg 𝕜 μ hμ n
  obtain ⟨hc, hs, hnn, h1, -⟩ := hβ
  have bc : Continuous fun x : GL (Fin n) 𝕜 => β x.val := by
    have : Continuous fun x : GL (Fin n) 𝕜 => ((β x.val : ℝ) : ℂ) := by
      have cv : Continuous (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) := Units.continuous_val
      exact Continuous.comp (g := fun x : Mx n 𝕜 => ((β x : ℝ) : ℂ)) hc.1 cv
    exact continuous_re.comp this
  have iC : ∀ F : GL (Fin n) 𝕜 → ℂ, Continuous F → Integrable (fun x => (β x.val : ℂ) * F x) ν := fun F hF =>
    (h _).1.1 (integrableGL_compactSupport_mul μ (fun x => (β x : ℂ)) hc F hF)
  have iR : Integrable (fun x : GL (Fin n) 𝕜 => β x.val) ν := by
    have := (iC (fun _ => 1) continuous_const).re
    simpa using this
  have hpos : 0 < ∫ x : GL (Fin n) 𝕜, β x.val ∂ν := by
    rw [integral_pos_iff_support_of_nonneg (fun x => hnn _) iR]
    exact (bc.isOpen_support).measure_pos ν ⟨1, h1.ne'⟩
  refine ⟨∫ x : GL (Fin n) 𝕜, β x.val ∂ν, hpos, fun φ g δ hφ hδ => ?_⟩
  set c := ∫ x : GL (Fin n) 𝕜, β x.val ∂ν with hcdef
  have i1 := iC (fun x => φ (g * x)) (hφ.comp (continuous_const.mul continuous_id))
  have i2 := iC (fun _ => φ g) continuous_const
  have e1 : ArchimedeanModels.Rb μ (MonoidHom.id _) (fun x => (β x.val : ℂ)) φ g = ∫ x, (β x.val : ℂ) * φ (g * x) ∂ν := by
    unfold ArchimedeanModels.Rb; rw [(h _).2]; rfl
  have e2 : (c : ℂ) * φ g = ∫ x : GL (Fin n) 𝕜, (β x.val : ℂ) * φ g ∂ν := by
    rw [integral_mul_const]; congr 1; exact integral_ofReal.symm
  rw [e1, e2, ← integral_sub i1 i2]
  have hb : ‖∫ x : GL (Fin n) 𝕜, ((β x.val : ℂ) * φ (g * x) - (β x.val : ℂ) * φ g) ∂ν‖ ≤ ∫ x : GL (Fin n) 𝕜, β x.val * δ ∂ν := by
    refine norm_integral_le_of_norm_le (iR.mul_const δ) (Eventually.of_forall fun x => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn x.val)]
    by_cases hx : β x.val = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (hδ x hx) (hnn _)
  rw [integral_mul_const] at hb
  rw [mul_comm δ c]; exact hb

end GeneralLinearForms.Proofs₂.AdmissibilityHeightBound
