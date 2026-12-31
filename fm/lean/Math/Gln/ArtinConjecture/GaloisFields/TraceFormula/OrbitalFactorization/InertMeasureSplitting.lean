import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorization.InertProductMeasure
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.hOneSplitI_holds : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HOneSplitI := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HOneSplitI
  intro k _ _ g N r v h
  exact ArtinGaloisProofs.InertOrbitCoordinates.main g v h N r
