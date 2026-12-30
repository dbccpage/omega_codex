import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.TranslatesAndCutoffs
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.Transposition

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransposeInverseIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.GodementJacquetDualIntegral₂ (trL map_transposeMap_matrixMeasure IG_comp_transposeInv_inv)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem igc_comp_tinv_inv_iff (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (F : GL (Fin n) 𝕜 → ℂ) : IGc μ (fun y => F (transposeInverse₃ y)⁻¹) ↔ IGc μ F := by
  unfold IGc
  have hme : MeasurableEmbedding (trL n 𝕜 : Mx n 𝕜 → Mx n 𝕜) := (trL n 𝕜).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  conv_rhs => rw [← map_transposeMap_matrixMeasure μ, hme.integrable_map_iff]
  refine integrable_congr (Eventually.of_forall fun X => ?_)
  have ed : (of (trL n 𝕜 X)).det = (of X).det := det_transpose (of X)
  simp only [Function.comp, ed]
  congr 1
  have et : of (trL n 𝕜 X) = (of X)ᵀ := rfl
  unfold ex0
  by_cases h : IsUnit (of X)
  · have h' : IsUnit (of (trL n 𝕜 X)) := by rw [et]; exact (isUnit_transpose _).2 h
    rw [dif_pos h, dif_pos h']
    show F (transposeInverse₃ h.unit)⁻¹ = F h'.unit
    congr 1
    exact Units.ext rfl
  · have h' : ¬ IsUnit (of (trL n 𝕜 X)) := by rw [et]; exact fun c => h ((isUnit_transpose _).1 c)
    rw [dif_neg h, dif_neg h']

theorem transposeInverse_inv {R : Type} [CommRing R] (x : GL (Fin n) R) : transposeInverse₃ x⁻¹ = (transposeInverse₃ x)⁻¹ := Units.ext rfl

theorem main : ArchimedeanModels.GroupIntegralInversionInvariant → HaarIntegralInverseTransposeInvariant := by
  intro higv n F
  have h := higv ℝ volume n (fun x => F (transposeInverse₃ x)) inferInstance
  simp only [transposeInverse_inv] at h
  exact ⟨by rw [← h.1, IG_comp_transposeInv_inv], by rw [← h.2, igc_comp_tinv_inv_iff]⟩

end GeneralLinearForms.Proofs₂.TransposeInverseIntegral
