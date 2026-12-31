import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.ToralFromLocalComponents
set_option autoImplicit false
theorem ArtinGalois.Fam.h0_toral_N2_holds : ArtinGalois.Fam.H0_toral_N2 := by
  unfold ArtinGalois.Fam.H0_toral_N2
  exact ArtinGaloisProofs.WeilDeligneToral.toral_of
