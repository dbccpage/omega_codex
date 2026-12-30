import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TorusSignCoordinates
def SignT0 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  NumberField.IsTotallyReal F → IsGalois F K → ∀ (N : ℕ) (t : (K →+* ℂ) → Fin N → ℂ),
    (∀ ι : K →+* ℂ, t ((starRingEnd ℂ).comp ι) = - t ι) → (∀ (γ : K ≃ₐ[F] K) (ι : K →+* ℂ), t (ι.comp γ.toRingHom) = t ι) →
    t = 0
end ArtinGalois.TorusSignCoordinates
