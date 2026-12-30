import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedHilbert90.Cocycles
set_option autoImplicit false
theorem ArtinGalois.AutomorphicHeckeAnalysis.InertUnfoldingInvariantMeasure.lang_unramifiedHilbert90_integralGL : ArtinGalois.AutomorphicHeckeAnalysis.InertUnfoldingInvariantMeasure.LangIntegralPoints := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertUnfoldingInvariantMeasure.LangIntegralPoints
  intro k _ _ G Q m s hS hs
  exact ArtinGaloisProofs.IntegralLangHilbertNinety.hilb90 Q s hS hs
