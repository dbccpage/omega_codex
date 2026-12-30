import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalEigenvectorLemmas
set_option autoImplicit false

theorem ArtinGalois.BaseChangeLemmaOfInputs.jSpanLoc_holds : ArtinGalois.BaseChangeLemmaOfInputs.JSpanLoc := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.JSpanLoc ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc
  intro _ _ _ F _ _ f w σ K' θ φ' hloc hsp h0 hop hK
  exact ArtinGaloisProofs.LocalEigenvectorSpan.main f w σ K' θ φ' hloc hsp h0 hop hK
