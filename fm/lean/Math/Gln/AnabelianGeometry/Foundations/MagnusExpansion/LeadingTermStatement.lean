import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoSymbolStatements

namespace PadicSections
namespace MagnusFiltration

def LeadingPartLiftIndependent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g → ∀ (w m : ℕ), 1 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ → ∀ c : FreeAlgebra ℤ (SL g), HasCoeffWeightGe p w m c →
      SurfaceWordRing.mk p g w (m + 1) c = 0 → ψ (leadingPartModP p w m c) = 0

end MagnusFiltration
end PadicSections
