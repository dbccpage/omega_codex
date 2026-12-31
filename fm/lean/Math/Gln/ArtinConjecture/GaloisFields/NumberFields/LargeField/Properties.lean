import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.EvenSurjective
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.EvenAndMonotone
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.RestrictionSurjective
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.Existence

set_option autoImplicit false

open ArtinGalois.Data in
theorem ArtinGalois.BNodes2.largeFieldClaims_holds : ArtinGalois.BNodes2.LargeFieldClaims := by
  unfold ArtinGalois.BNodes2.LargeFieldClaims
  intro hB p _ d1 d2 d3 d4 d5 d6 d7 d8
  refine ⟨ArtinGalois.BNodes6.largeEx_holds hB p d1 d2 d3 d4 d5 d6 d7 d8, fun d9 => ?_⟩
  exact ⟨ArtinGalois.BNodes6.i9Even_holds p d1 d2 d3 d4 d5 d6 d7 d8 d9,
    ArtinGalois.BNodes6.i9Onto_holds p d1 d2 d3 d4 d5 d6 d7 d8 d9,
    ArtinGalois.BNodes6.i9Mono_holds p d1 d2 d3 d4 d5 d6 d7 d8 d9⟩
