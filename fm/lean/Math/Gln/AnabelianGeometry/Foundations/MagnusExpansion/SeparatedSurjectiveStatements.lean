import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoSymbolClauses

namespace PadicSections
namespace MagnusFiltration

def SurfaceStepsMeetTrivial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} → ∀ (w : ℕ), 1 ≤ w → (⨅ m, SurfaceMagnusStep p g w x m) = ⊥

def AbelianizationSurjective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
    ∀ v : SL g → ℤ_[p], ∃ f, ab f = v

end MagnusFiltration
end PadicSections
