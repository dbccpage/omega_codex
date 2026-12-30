import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem hurwitzFixedPlacesOfElement_of_primeDegree_of_match (hSt : HurwitzPrimeDegreeGalois) (hM : FixedPlacesMatchUniqueExtension) :
    HurwitzFixedPlacesOfElement := by
  intro l a hl K F E _ _ _ _ _ _ _ _ _ _ hlK hF ha σ hσ g₁ g₂ h₁ h₂
  letI : Algebra K (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
    ((algebraMap F (IntermediateField.fixedField (Subgroup.zpowers σ))).comp (algebraMap K F)).toAlgebra
  letI : Algebra K (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) :=
    ((algebraMap F (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l)))).comp (algebraMap K F)).toAlgebra
  letI : Algebra (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) :=
    (IntermediateField.inclusion (fixedField_zpowers_le_fixedField_zpowers_pow σ l)).toRingHom.toAlgebra
  obtain ⟨hT, hFD, hG, hr, hF1, hfin, hcard⟩ := hM l a hl K F E hlK hF ha σ hσ
  obtain ⟨hf, he⟩ := hSt l hl K _ _ hlK hF1 hr g₁ g₂ h₁ h₂
  exact ⟨hfin.2 hf, by rw [hcard]; exact he⟩

end G
end PadicSections
