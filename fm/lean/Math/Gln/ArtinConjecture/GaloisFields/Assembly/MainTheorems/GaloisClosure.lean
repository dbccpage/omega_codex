import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.top_w
open DworkFamily.St

theorem finGal_closure (K : Fld) [NumberField K] :
    ArtinGalois.Data.FinGal (IntermediateField.normalClosure ℚ K Qb) := by
  haveI : FiniteDimensional ℚ K := inferInstance
  haveI : Normal ℚ (IntermediateField.normalClosure ℚ K Qb) := normalClosure.normal ℚ K Qb
  exact ⟨inferInstance, ⟨⟩⟩

end ArtinGaloisProofs.top_w

namespace ArtinGalois.TopJ
open DworkFamily.St

theorem inducibilityImplication_holds : InducibilityImplication := by
  intro hA hB K _ hK
  set L := IntermediateField.normalClosure ℚ K Qb
  have hle : K ≤ L := K.le_normalClosure
  have hg := ArtinGaloisProofs.top_w.finGal_closure K
  haveI := hg.2
  exact hA L K hg.1 inferInstance hle (hB L K hg hle hK)

end ArtinGalois.TopJ
