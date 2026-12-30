import Gln.ArtinConjecture.GaloisFields.RealGroups.Smoothness.ExponentialDerivative
set_option autoImplicit false

theorem ArtinGalois.HarmonicFormComparison.smoothP_holds : ArtinGalois.HarmonicFormComparison.SmoothP := by
  unfold ArtinGalois.HarmonicFormComparison.SmoothP
  intro B D j _ φ
  exact ⟨⟨fun h g => ArtinGaloisProofs.SmoothLocalLogarithm.fwd D j φ h g, ArtinGaloisProofs.SmoothLocalLogarithm.bwd D j φ⟩,
    fun h g p => ArtinGaloisProofs.SmoothLocalLogarithm.deriv_part D j φ h g p⟩
