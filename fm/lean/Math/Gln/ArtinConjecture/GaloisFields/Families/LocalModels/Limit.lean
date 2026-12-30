import Gln.ArtinConjecture.GaloisFields.Families.LocalModels.LimitAndHecke
set_option autoImplicit false

theorem ArtinGalois.Fam.inverseLimitOfLevelwiseLimit_holds : ArtinGalois.Fam.InverseLimitOfLevelwiseLimit := by
  unfold ArtinGalois.Fam.InverseLimitOfLevelwiseLimit
  exact ArtinGaloisProofs.LocalModelInverseLimit.top
