import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.Assembly
set_option autoImplicit false
theorem ArtinGalois.Fam.directSummandOfUniformizers_holds : ArtinGalois.Fam.DirectSummandOfUniformizers := by
  unfold ArtinGalois.Fam.DirectSummandOfUniformizers
  intro hops hGS hOF _ hGP hRC hE4
  exact ArtinGaloisProofs.ResCorHomologicalComparison.levelZeroDirectSummand_of hops hGS hOF hGP hRC hE4
