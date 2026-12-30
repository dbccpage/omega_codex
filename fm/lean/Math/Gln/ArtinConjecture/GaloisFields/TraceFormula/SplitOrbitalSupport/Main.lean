import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalSupport.IntegrandSupport
set_option autoImplicit false

theorem ArtinGalois.EllipticWhittakerLocal.xS1supp_holds : ArtinGalois.EllipticWhittakerLocal.SplitIntegrandSupportAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitIntegrandSupportAllFields
  intro F k _ _ _ _ _
  exact ArtinGaloisProofs.IwasawaCoordinateBounds.st
