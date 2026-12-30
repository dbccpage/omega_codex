import Gln.ArtinConjecture.GaloisFields.Families.ModelComparison.LevelLowering
set_option autoImplicit false

theorem ArtinGalois.Fam.uniformLevelOfTwoLevelLowering_holds : ArtinGalois.Fam.UniformLevelOfTwoLevelLowering := by
  unfold ArtinGalois.Fam.UniformLevelOfTwoLevelLowering
  intro hLD hOU
  exact ArtinGaloisProofs.fmc0.core hLD hOU
