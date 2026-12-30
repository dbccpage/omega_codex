import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertTestFunctions.UnfoldedIntegral
set_option autoImplicit false
open NumberField MeasureTheory

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertUnfoldingInvariantMeasure.inertUnfoldingOfInvariantMeasure_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertUnfoldingInvariantMeasure.InertUnfoldingOfInvariantMeasure := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertUnfoldingInvariantMeasure.InertUnfoldingOfInvariantMeasure
  intro hN hL
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.InertLocalUnfolding
  intro k _ _ G Q m σ t hD W hW
  have hex := hN k G Q m
  have hμ : ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.nμ Q m = hex.choose := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.nμ; rw [dif_pos hex]
  rw [hμ]
  exact ArtinGaloisProofs.InertUnfolding.main_abs Q σ hD W hW t (fun s hs => hL k G Q m s hs.1 hs.2) hex.choose
    (fun g => hex.choose_spec.1.2.2.2 g) hex.choose_spec.2
