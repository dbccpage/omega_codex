import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Periods

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Places Set
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (D : PrimeDivisors L Nat.Primes) (K : ℕ → (Z → ℝ) → L.Sub Unit) (p : Nat.Primes)
  (v : L.Place)

def Parted (Δ : Finset Z) : Prop := ∀ (w : ℕ) (ξ : ℝ) (φ ψ : Z → ℝ), IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w →
  (∀ z, 0 < (φ ⊔ ψ) z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) → (∀ u ∈ Δ, ∀ z, min (φ z) (ψ (z * u)) = 0) → val v (K w φ) ⊔ val v (K w ψ) = ⊤

def Branches (σ : Z) (c : ℝ) : Prop := ∀ (w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → mass ψ < w → mass α < w → ∀ h > 0,
  (∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * σ⁻¹)) → ReductionLE v (h * c * Real.log p * D.ord p v) (K w ψ) (K w α)

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
