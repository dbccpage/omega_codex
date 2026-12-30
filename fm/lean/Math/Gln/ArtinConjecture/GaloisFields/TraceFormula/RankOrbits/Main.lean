import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.Unfolding
set_option autoImplicit false

theorem ArtinGalois.ConditionalImplications.orbitalRankTermOfConjInvariance_holds : ArtinGalois.ConditionalImplications.OrbitalRankTermOfConjInvariance := by
  unfold ArtinGalois.ConditionalImplications.OrbitalRankTermOfConjInvariance ArtinGalois.ConditionalImplications.OrbitalRankTermOfUnfolding
  exact fun hC2 hUD hY _ hCD => ArtinGaloisProofs.RankOrbits.xRk_of (ArtinGaloisProofs.RankOrbits.rankOrbitUnfolding_of_conjPreservesMeasure hUD hY hC2 hCD)
