import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.PartnerExistence
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicCharacterModule.AxisData
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.RestrictionSurjective

set_option autoImplicit false

theorem ArtinGalois.J5.partnerB2_exists_holds : ArtinGalois.J5.PartnerB2_exists := by
  unfold ArtinGalois.J5.PartnerB2_exists
  intro B Δ
  have hc := ArtinGalois.AutomorphyLiftingGlobalData.conjugationExistsOfOnto_holds ArtinGalois.BNodes6.i9Onto_holds
  have ha := ArtinGalois.AutomorphyLiftingGlobalData.c_axis_holds
  unfold ArtinGalois.BNodes.ForAllGlobalDataNine at hc
  unfold ArtinGalois.AutomorphyLiftingGlobalData.C_axis ArtinGalois.BNodes.ForAllGlobalDataNine at ha
  exact ⟨hc _ _ _ _ _ _ _ _ _ Δ.d9, ha _ _ _ _ _ _ _ _ _ Δ.d9⟩
