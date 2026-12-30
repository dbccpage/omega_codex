import Gln.ArtinConjecture.GaloisFields.Families.HidaNeighbourhood.Separation
set_option autoImplicit false

theorem ArtinGalois.Fam.NearbyPoints.nearSep_holds : ArtinGalois.Fam.NearbyPoints.NearSep := by
  unfold ArtinGalois.Fam.NearbyPoints.NearSep
  exact ArtinGaloisProofs.ComponentSeparation.main
