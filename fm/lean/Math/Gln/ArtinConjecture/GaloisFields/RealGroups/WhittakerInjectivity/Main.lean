import Gln.ArtinConjecture.GaloisFields.RealGroups.WhittakerInjectivity.Vanishing
set_option autoImplicit false

theorem ArtinGalois.EllipticWhittakerLocal.columnInductionOfFourier_holds : ArtinGalois.EllipticWhittakerLocal.ColumnInductionOfFourier := by
  unfold ArtinGalois.EllipticWhittakerLocal.ColumnInductionOfFourier ArtinGalois.EllipticWhittakerLocal.WhittakerColumnInduction
  intro hF hI N κ C Φ ψ hN hκ hΦ hdec hψ hψ1 hψR _ hW s hs
  exact ArtinGaloisProofs.a5_l2c.main hF hI hN hκ hΦ hdec hψ hψ1 hψR hW s hs
