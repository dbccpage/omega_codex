import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.Basic

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def groupCellBound : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (Q : Dist p F), Continuous φ → ProP p F →
    (∀ V : Subgroup F, IsOpen (V : Set F) →
      HasAbelianisationCoordinates p V ∧ Fr p V ∧ HasOrderTwoGrowthOnCosets p Q V ∧ HasIntegralCharacterTransforms p Q V ∧ HasPrincipalUnitEigenvalues p φ V) →
    Rat p Q → HypPow p Q → Inv p Q φ → (∀ g : F, Inv p Q fun x => g * x * g⁻¹) →
    ∀ (V : Subgroup F) (z : F) (j : ℕ) (lam lam' : F → ℤ_[p]) (u u' : ℤ_[p]),
      IsOpen (V : Set F) → z ∈ V → z ∉ NN p 1 V → Keeps (φ ^ p ^ j : MulAut F) V →
      IsHom p V lam → IsHom p V lam' →
      (∀ x ∈ V, lam ((φ ^ p ^ j : MulAut F) x) = u * lam x) →
      (∀ x ∈ V, lam' ((φ ^ p ^ j : MulAut F) x) = u' * lam' x) →
      u ∈ U2 p → u' ∈ U2 p → u ≠ u' → lam z ≠ 0 → lam' z ≠ 0 →
      ∃ n₁ C : ℕ, ∀ w : F, z⁻¹ * w ∈ NN p n₁ V → ∀ k ≥ n₁,
        ∀ g : LocallyConstant F ℂ_[p], IsInd p g {x | w⁻¹ * x ∈ NN p k V} →
          ‖(V.index : ℂ_[p]) * Q g‖ ≤ (p : ℝ) ^ (k + C)

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
