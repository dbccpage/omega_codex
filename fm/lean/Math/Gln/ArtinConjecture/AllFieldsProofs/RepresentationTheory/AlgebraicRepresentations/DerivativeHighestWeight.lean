import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.DerivativeDefs
set_option autoImplicit false
noncomputable section

theorem ArtinAllFieldsProofs.P3_11.derivativeModuleReduction_holds : ArtinAllFieldsProofs.P3_11.DerivativeModuleReduction := by
  unfold ArtinAllFieldsProofs.P3_11.DerivativeModuleReduction
  intro hc hg hv hi n d ξ lam h
  exact ⟨hg n d ξ lam h (hc n d ξ lam h), hv n d ξ lam h, hi n d ξ lam h⟩
