import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrinciple.Hilbert90
set_option autoImplicit false

theorem ArtinGalois.BNodes9.hasse2_holds : ArtinGalois.BNodes9.Hasse2 := by
  unfold ArtinGalois.BNodes9.Hasse2
  intro F hF z hz hloc
  have := hF
  exact ArtinGaloisProofs.B3has2.main F z hz hloc
