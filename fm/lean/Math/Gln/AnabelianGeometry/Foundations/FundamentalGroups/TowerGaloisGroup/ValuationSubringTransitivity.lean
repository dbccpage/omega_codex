import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

theorem exists_fixing_algEquiv_conj_valuationSubring {L A : Type} [Field L] [Field A] [Algebra L A]
    (E E' : IntermediateField L A) (h : E ≤ E') (hG : IsGalois L E')
    (W W' : ValuationSubring E')
    (hWW : ∀ y : E, (IntermediateField.inclusion h y ∈ W ↔ IntermediateField.inclusion h y ∈ W')) :
    ∃ g : E' ≃ₐ[L] E', (∀ y : E, g (IntermediateField.inclusion h y) = IntermediateField.inclusion h y) ∧
      ∀ a, a ∈ W' ↔ g.symm a ∈ W := by
  let _ : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hmap : ∀ y : E, algebraMap E E' y = IntermediateField.inclusion h y := fun _ => rfl
  have : IsScalarTower L E E' := IsScalarTower.of_algebraMap_eq fun x => by
    rw [hmap]
    exact ((IntermediateField.inclusion h).commutes x).symm
  have hG' : IsGalois E E' := IsGalois.tower_top_of_isGalois L E E'
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main E E' hG' W W' (fun a => by rw [hmap]; exact hWW a)
  refine ⟨σ.restrictScalars L, fun y => ?_, fun a => ?_⟩
  · rw [← hmap]
    exact σ.commutes y
  · change a ∈ W' ↔ σ.symm a ∈ W
    rw [← hσ (σ.symm a), AlgEquiv.apply_symm_apply]

end G
end PadicSections

end
