import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.SliceFamily
set_option autoImplicit false
noncomputable section

open ArtinGalois.Fam ArtinGaloisProofs.SliceBasicProperties in
theorem ArtinGalois.Fam.sliceBasicProperties_holds : ArtinGalois.Fam.SliceImplication := by
  unfold ArtinGalois.Fam.SliceImplication
  intro _ hUp hO hS hF _ h10
  unfold ArtinGalois.Fam.SliceBasicProperties ArtinGalois.Fam.AllAx
  intro B D c A 𝔊 φ0 𝓕 a _ b S
  exact ⟨fun Λ' _ _ _ _ _ P' hinj hP hPP => extend_slice hUp hF S Λ' P' hinj hP hPP,
    exists_family hUp hO hS hF ((h10 B D A).2 a.j a.hj).1 S, exists_hyper hUp hO hS hF S⟩
