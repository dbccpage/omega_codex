import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LevelLoweringReduction
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.levelLoweringOfInclusion_holds : ArtinGalois.Fam.LevelLoweringOfInclusion := by
  unfold ArtinGalois.Fam.LevelLoweringOfInclusion
  exact ArtinGaloisProofs.LevelMatchingDescent.reduce
