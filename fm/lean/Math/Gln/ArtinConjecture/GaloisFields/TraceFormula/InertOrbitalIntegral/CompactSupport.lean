import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.SliceCompactSupport
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.hSuppI_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.HSuppI := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.HSuppI ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions
  intro F k _ _ _ _ _ G Q m r' ω Φ hT hr t
  exact ArtinGaloisProofs.InertSliceCompactSupport.supp Q Φ hT.2.2.1 hr t
