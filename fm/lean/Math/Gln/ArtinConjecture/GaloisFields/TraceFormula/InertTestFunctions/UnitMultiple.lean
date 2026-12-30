import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertTestFunctions.UnitMultipleLemmas
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.cPin_holds : ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.InertTestFunctionIsIndicator := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.InertTestFunctionIsIndicator
  intro _ _ _ _ _ _ _ _ k _ _ k' L K _ _ hS T gc _ g n O _
  exact ⟨0, fun κ _ Tw _ S hY v hv h => ArtinGaloisProofs.InertCentralTwistIntegrality.main S hY v hv h⟩
