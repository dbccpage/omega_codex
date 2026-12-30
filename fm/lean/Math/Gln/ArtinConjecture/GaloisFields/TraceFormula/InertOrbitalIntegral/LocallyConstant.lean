import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.InertLocalSupport
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.SliceLocallyConstant
set_option autoImplicit false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.inertOrbitalIntegral_locallyConstant_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.InertSliceLocallyConstant := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.InertSliceLocallyConstant ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions
  intro F k _ _ _ _ _ G Q m r' ω Φ hΦ hr t
  obtain ⟨-, ⟨V, hVn, hV⟩, hcs, -⟩ := hΦ
  exact ArtinGaloisProofs.SliceLocalConstancy.slice_lc Q (by omega) Φ V hVn hV hcs t
