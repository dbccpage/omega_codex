import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.InertLocalSupport
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.BlockConjugation
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.hBigI_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.InertSliceVanishesLargeDet := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.InertSliceVanishesLargeDet ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions
  intro F k _ _ _ _ _ G Q m r' ω Φ hT hr
  exact ArtinGaloisProofs.InertLocalKernelBlocks.big Q m r' ω Φ hT hr

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.inertLocalOrbitalOfPieces_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.InertLocalOrbitalOfPieces := by
  intro hB hM hS hL
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocI2 ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions
  intro F k _ _ _ _ _ G Q m r' ω Φ hT hr
  obtain ⟨t₀, ht⟩ := hB F k G Q m r' ω Φ hT hr
  obtain ⟨V, hV, hVc, hVm, hVi⟩ := hM F k G Q m r' ω Φ hT hr
  exact ⟨t₀, V, hV, hVc, hVm, ht, hVi, fun t => ⟨hL F k G Q m r' ω Φ hT hr t, hS F k G Q m r' ω Φ hT hr t⟩⟩
