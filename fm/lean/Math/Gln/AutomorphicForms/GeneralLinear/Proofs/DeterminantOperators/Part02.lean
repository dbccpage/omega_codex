import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.FourierSupportCommutation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.MatrixFourierTransform.DeterminantOperator

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantOperatorSecondLemma
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators
open GeneralLinearForms.Proofs₂.FourierDeterminantOperator (T T_val tsupport_detOperator_subset)

theorem main : ArchimedeanModels.DeterminantOperatorFourierTransform → DeterminantOperatorTestFunctions := by
  intro _ 𝕜 _ n β hβ
  obtain ⟨⟨hc, hs, hu⟩, hd⟩ := hβ
  let Ψ : 𝓢(Mx n 𝕜, ℂ) := hs.toSchwartzMap hd
  have hΨ : (Ψ : Mx n 𝕜 → ℂ) = β := rfl
  have ht : tsupport (T Ψ) ⊆ tsupport β := by
    have := tsupport_detOperator_subset Ψ
    rwa [hΨ] at this
  have he : MatrixDetOperator β = (T Ψ : Mx n 𝕜 → ℂ) := by
    funext x
    unfold MatrixDetOperator ex0
    split_ifs with h
    · have := T_val Ψ h.unit
      rw [IsUnit.unit_spec] at this
      exact this.symm
    · exact (image_eq_zero_of_notMem_tsupport fun hx => h (hu (ht hx))).symm
  rw [he]
  exact ⟨⟨⟨(T Ψ).continuous, hs.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hu⟩, (T Ψ).smooth _⟩, ht⟩

end GeneralLinearForms.Proofs₂.DeterminantOperatorSecondLemma
