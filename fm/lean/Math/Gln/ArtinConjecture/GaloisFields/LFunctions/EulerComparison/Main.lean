import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerComparison.Comparison
set_option autoImplicit false

theorem ArtinGalois.EulerProductComparison.uniformLocalLanglandsBridgeAssembly_holds : ArtinGalois.EulerProductComparison.UniformLocalLanglandsBridgeAssembly := by
  unfold ArtinGalois.EulerProductComparison.UniformLocalLanglandsBridgeAssembly
  intro h0 h1 h2 h3 h5 h6 hT hL1
  exact ArtinGaloisProofs.a4q.join hL1 (ArtinGaloisProofs.a4q.ec h0 h1 h2 h3 h5 h6 hT)
