import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentationCount.Bound
set_option autoImplicit false

theorem ArtinGalois.EllipticWhittakerLocal.e1f_holds : ArtinGalois.EllipticWhittakerLocal.E1f := by
  unfold ArtinGalois.EllipticWhittakerLocal.E1f
  exact fun hc hd => ArtinGaloisProofs.a5_e1f.main hc hd
