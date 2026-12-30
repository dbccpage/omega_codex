import Gln.ArtinConjecture.GaloisFields.Families.KonigLemma.RetractReduction
set_option autoImplicit false
open ArtinGalois.Fam

theorem ArtinGalois.Fam.konigRetN_holds : ArtinGalois.Fam.KonigRetN := by
  unfold ArtinGalois.Fam.KonigRetN
  intro hFin hRed hH hS hL hAK hOF
  unfold ArtinGalois.Fam.KonigRet
  intro B D c W0 C n j cc F hT hex
  exact ArtinGaloisProofs.KonigRetractReduction.main hFin hRed hH hS hL hAK hOF hT hex
