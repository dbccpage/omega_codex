import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.Bound
set_option autoImplicit false

theorem ArtinGalois.DC.specCP_holds : ArtinGalois.DC.SpecCP := by
  unfold ArtinGalois.DC.SpecCP
  intro k _ _ B _ _ _ _ _ N C S A F l p bb κ f _ ι w₀ w₁ π₀ σ₀ d Λ hH hSp hC h₁ m m' θ hm hmm hθ hθ' hfd
  exact ArtinGaloisProofs.B3spec.main k B N C S A F l p bb κ f ι w₀ w₁ π₀ σ₀ d Λ hH hSp hC h₁ m m' θ hθ hθ' hfd
