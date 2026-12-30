import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalRestriction
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtension.SplittingField
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.UnramifiedRestrictionExistence.unrOne_holds : ArtinGalois.UnramifiedRestrictionExistence.UnrOne := by
  unfold ArtinGalois.UnramifiedRestrictionExistence.UnrOne
  intro x n hn
  obtain ⟨y, j, hN, hM⟩ := ArtinGaloisProofs.unrOne.main x n hn
  exact ⟨y, j, hN, hM⟩
