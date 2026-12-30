import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.SatakeParametersOfPoint
set_option autoImplicit false
theorem ArtinGalois.Fam.h9_iso_N2_holds : ArtinGalois.Fam.H9_iso_N2 := by
  unfold ArtinGalois.Fam.H9_iso_N2
  exact ArtinGaloisProofs.GenEigenLimitMap.h9_iso_of
