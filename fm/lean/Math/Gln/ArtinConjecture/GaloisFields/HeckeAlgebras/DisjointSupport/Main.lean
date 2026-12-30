import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.OperatorExpansion
set_option autoImplicit false

theorem ArtinGalois.Fam.distinctPlacesCommuteAllBases_holds : ArtinGalois.Fam.DistinctPlacesCommuteAllBases := by
  unfold ArtinGalois.Fam.DistinctPlacesCommuteAllBases
  intro B
  exact ArtinGaloisProofs.OperatorSupportExpansion.main
