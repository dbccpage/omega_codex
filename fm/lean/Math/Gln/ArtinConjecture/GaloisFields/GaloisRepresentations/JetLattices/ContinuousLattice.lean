import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.LatticeFromBound
set_option autoImplicit false

theorem ArtinGalois.JetResidueLattice.latAsmC_holds : ArtinGalois.JetResidueLattice.LatAsmC := by
  unfold ArtinGalois.JetResidueLattice.LatAsmC
  exact ArtinGaloisProofs.jllat.lat_of
