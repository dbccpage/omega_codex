import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.Statements

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def characterTraceMeanIntegral : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    (D : Module.End ℚ_[p] M) (m : ℤ_[p]) (G : Type) [Group G] [Fintype G]
    (χ : G → Module.End ℚ_[p] M) (ψ : G → ℂ_[p]),
    (⨆ w : ℤ_[p], Module.End.eigenspace D (w : ℚ_[p])) = ⊤ → (∀ g, Commute D (χ g)) →
      (∀ g h, χ (g * h) = χ h * χ g) → (∀ g h, ψ (g * h) = ψ g * ψ h) →
        ‖((Fintype.card G : ℂ_[p]))⁻¹ * ∑ g, ψ g *
          algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace ℚ_[p] M (D * (D - (m : ℚ_[p]) • 1) * χ g))‖ ≤ 1

end
end AbsoluteGrothendieck.SecondMomentModules
