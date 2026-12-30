import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalEmbedding
set_option autoImplicit false
open IsDedekindDomain
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.locEx_holds : ArtinGalois.Fam.LocEx := by
  unfold ArtinGalois.Fam.LocEx
  intro B D w a
  refine ⟨ArtinGaloisProofs.LocalElementExistence.locU w a, ?_⟩
  unfold ArtinGalois.Fam.IsLocAt
  refine ⟨?_, ?_⟩
  · exact ArtinGaloisProofs.LocalElementExistence.map_localMatrixEmbedding_self w a.val
  · intro w' hw'
    exact Units.ext (ArtinGaloisProofs.LocalElementExistence.map_localMatrixEmbedding_of_ne w w' hw' a.val)
