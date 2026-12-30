import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.ClosedEmbedding
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints.pts_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints.Pts := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints.Pts
  intro _ _ _ _ _ k _ _ c hc n e _ he
  obtain ⟨E⟩ := ArtinGaloisProofs.ConjugationFixedRationalPoints.exE (k := k)
  exact ⟨E, ArtinGaloisProofs.ConjugationFixedRationalPoints.Φ_closed e he E, ArtinGaloisProofs.ConjugationFixedRationalPoints.Φ_range c hc e he E,
    ArtinGaloisProofs.ConjugationFixedRationalPoints.pts_rat c hc e he E⟩
