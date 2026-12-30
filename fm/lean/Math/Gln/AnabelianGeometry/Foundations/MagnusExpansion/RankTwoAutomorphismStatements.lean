import Gln.AnabelianGeometry.Foundations.MagnusExpansion.LeadingTermStatement
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoDivisibleStatement

namespace PadicSections
namespace MagnusFiltration

open Matrix

def AutLeadingDerivationAb : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w : ℕ), 2 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ →
    (∀ φ : MulAut F, Continuous φ → ∀ v, 1 ≤ v →
      (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + v)) →
      ∃ Δ : A →ₗ[ZMod p] A, (∀ a b, Δ (a * b) = Δ a * b + a * Δ b) ∧
        ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m,
          SurfaceMagnusSymbol p g w x ψ (m + v) (f⁻¹ * φ f) = Δ (SurfaceMagnusSymbol p g w x ψ m f)) ∧
    (∀ φ : MulAut F, Continuous φ →
      (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + 1)) →
      ∀ (n : ℕ) (f : F), f⁻¹ * (φ ^ p ^ n) f ∈ SurfaceMagnusStep p g w x (w + n + 1) ∧
        ∃ v : SL g → ℤ_[p], SurfaceMagnusSymbol p g w x ψ (w + n + 1) (f⁻¹ * (φ ^ p ^ n) f) = ψ (letterCombination p v))

def RankTwoSurfaceImplication : Prop :=
  RankTwoAdaptedLetters → RankTwoWordDataAdditive → SurfaceStepFiltration → SurfaceSymbolProperties → AutLeadingDerivationAb → RankTwoSurfaceWordsDivisible

end MagnusFiltration
end PadicSections
