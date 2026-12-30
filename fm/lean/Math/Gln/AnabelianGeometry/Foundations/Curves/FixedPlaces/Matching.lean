import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.ElementOrder
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.MatchingLemmas
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.PlaceBijection

noncomputable section

namespace PadicSections
namespace G

theorem fixedPlacesMatchUniqueExtension_holds : FixedPlacesMatchUniqueExtension := by
  intro l a hl K F E _ _ _ _ _ _ _ _ _ _ _ hF hd σ hσ
  obtain ⟨b, hb⟩ := orderOf_eq_prime_pow_succ_of_ne_one hl hd σ hσ
  have hfin := primePowerDegree_fin hl hd σ hσ
  refine ⟨?_, ?_, isGalois_fixedField_zpowers_pow σ l, hfin,
    isFunField_fixedField (K := K) _ hF, fixedField_zpowers_places σ hb⟩
  · let _ : Algebra K (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
      ((algebraMap F (IntermediateField.fixedField (Subgroup.zpowers σ))).comp (algebraMap K F)).toAlgebra
    let _ : Algebra K (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) :=
      ((algebraMap F (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l)))).comp (algebraMap K F)).toAlgebra
    let _ : Algebra (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) :=
      (IntermediateField.inclusion (fixedField_zpowers_le_fixedField_zpowers_pow σ l)).toRingHom.toAlgebra
    exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  · let _ : Algebra (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) :=
      (IntermediateField.inclusion (fixedField_zpowers_le_fixedField_zpowers_pow σ l)).toRingHom.toAlgebra
    have hpos : 0 < Module.finrank (IntermediateField.fixedField (Subgroup.zpowers σ))
        (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) := by
      rw [hfin]; exact hl.pos
    exact Module.finite_of_finrank_pos hpos

end G
end PadicSections
