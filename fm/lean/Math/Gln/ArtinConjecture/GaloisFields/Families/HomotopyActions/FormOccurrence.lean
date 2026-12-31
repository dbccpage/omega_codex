import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.FormDimensionBound
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.FiniteOrderCharacters
set_option autoImplicit false
theorem ArtinGalois.Fam.h0_form_N2_holds : ArtinGalois.Fam.H0_form_N2 := by
  unfold ArtinGalois.Fam.H0_form_N2
  exact ArtinGaloisProofs.FormOccurrence.H0_form_of
