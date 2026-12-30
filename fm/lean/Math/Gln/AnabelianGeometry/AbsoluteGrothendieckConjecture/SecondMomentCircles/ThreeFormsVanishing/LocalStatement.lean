import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.CharacterBound

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def localThreeFormsVanishing : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (B : ℝ) (Φ : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (lam : Fin 3 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (u : Fin 3 → ℤ_[p]),
    (∀ x i, ‖Φ x i - x i‖ < 1) → (∀ j x, lam j (Φ x) = u j * lam j x) → (∀ j, u j ∈ U2 p) →
    Function.Injective u → HasOrderTwoGrowth p μ → FT p μ B → Rat p μ → Inv p μ Φ → Sc p μ →
    ∀ (a : Lat p ι) (V n : ℕ), (∀ j, InvPrimePow₂ p V ≤ ‖lam j a‖) → V + 2 ≤ n →
    ∀ g, IsInd p g (cell p n a) → μ g = 0

def lt_PhiPow : Prop :=
  ∀ (ι : Type) [Fintype ι] (Φ : Lat p ι →ₗ[ℤ_[p]] Lat p ι), (∀ x i, ‖Φ x i - x i‖ < 1) →
    ∀ (k : ℕ) (x : Lat p ι) (i : ι), ‖(Φ ^ (p ^ k)) x i - x i‖ ≤ InvPrimePow₂ p (k + 1)

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
