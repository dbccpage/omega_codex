import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalWeights.WhittakerVectorsLemmas
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Uw.kirillovWitnessesOfLocalPieces_holds : ArtinGalois.AutomorphicHeckeAnalysis.Uw.KirillovWitnessesOfLocalPieces := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Uw.KirillovWitnessesOfLocalPieces
  intro hLoc hSph hRS hRI hDual _ _ _ _ _ _ _
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mz.KirillovWitnessesNormalised
  intro hH k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hN S hY i τ
  exact ArtinGaloisProofs.WhittakerOutsideBadPlaces.main hSph hLoc hN hn S hY i τ
    (hRS hH k k' L K hS T gc hB g n O hn κ Tw hN S hY i τ)
    (hRI hH k k' L K hS T gc hB g n O hn κ Tw hN S hY i τ)
    (hDual hH k k' L K hS T gc hB g n O hn κ Tw hN S hY i τ)
