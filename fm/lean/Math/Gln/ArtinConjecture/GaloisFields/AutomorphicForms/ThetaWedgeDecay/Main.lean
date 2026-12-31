import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaWedgeDecay.Decay
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder ContDiff
noncomputable section

theorem ArtinGalois.ThetaKernelLeibniz.omegaRayDecay_holds : ArtinGalois.ThetaKernelLeibniz.OmegaRayDecay := by
  unfold ArtinGalois.ThetaKernelLeibniz.OmegaRayDecay
  intro hD _ hP K _ _ N X φ η hη hφ a a' x hx C hCc hC M
  exact ArtinGaloisProofs.OmegaLeibnizDecay.dec X hD hP η hη hφ a a' hx hCc hC M

theorem ArtinGalois.ThetaKernelLeibniz.omegaRationalInvariance_holds : ArtinGalois.ThetaKernelLeibniz.OmegaRationalInvariance := by
  unfold ArtinGalois.ThetaKernelLeibniz.OmegaRationalInvariance
  intro K _ _ N X φ η hη hφ a a' p hp W
  exact ⟨fun g => ArtinGaloisProofs.OmegaLeibnizDecay.inv_g X hφ hη a a' hp W g,
    fun u hu => ArtinGaloisProofs.OmegaLeibnizDecay.inv_u X hφ hη a a' hp W hu⟩
