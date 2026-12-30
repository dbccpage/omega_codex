import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.NormalOperators

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.CommutingNormalSpectralBound
open ArtinGalois.NoncuspidalSpectrum

def SpectralBoundNonneg : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (R : Type) [CommRing R] [Algebra ℂ R]
    (ρ : R →ₐ[ℂ] (V →L[ℂ] V)) (g : V →L[ℂ] V), NormalAct ρ →
    (∀ h, Commute g (ρ h) ∧ Commute g (star (ρ h))) → ∀ (h : R) (n : ℕ) (B : ℝ), 0 ≤ B →
    (∀ z lam, JSp ρ (star g * g) z lam → ‖z h‖ ^ 2 * ‖lam‖ ^ n ≤ B) →
    ‖ρ h * g ^ n‖ ^ 2 ≤ B

def OperatorLemmaOfSpectralBoundNonneg : Prop := SpectralBoundNonneg → L4

end ArtinGalois.CommutingNormalSpectralBound

end
