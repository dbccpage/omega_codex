import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.DecayOfAverage
set_option autoImplicit false

theorem ArtinGalois.EllipticWhittakerLocal.unitaryAverageDecayClaim_holds : ArtinGalois.EllipticWhittakerLocal.UnitaryAverageDecayClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.UnitaryAverageDecayClaim ArtinGalois.EllipticWhittakerLocal.UnitaryAverageDerivativeDecay
  intro N κ μ ν α v Φ hN hμ hν hα hv hΦ hD
  exact ArtinGaloisProofs.AverageDecay.decay_phiAvg κ μ ν α v Φ hN hμ hν hα hv hΦ hD
