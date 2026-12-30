import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GroupTwoEigenformLemma : Prop :=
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
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z' : F, z⁻¹ * z' ∈ NN p n₀ V →
        ∀ f : LocallyConstant F ℂ_[p], IsInd p f {x | z'⁻¹ * x ∈ NN p n V} → Q f = 0


open Classical in
def IsAbelianisationChart {F : Type} [Group F] [TopologicalSpace F] (Q : Dist p F) (W : Subgroup F)
    (h : ℕ) (π : F → Lat p (Fin h)) (μ : Dist p (Lat p (Fin h))) : Prop :=
  (∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y) ∧
  (∀ a : Lat p (Fin h), ∃ x ∈ W, π x = a) ∧
  (∀ i, IsHom p W fun x => π x i) ∧
  (∀ lam, IsHom p W lam → ∃ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], ∀ x ∈ W, lam x = l (π x)) ∧
  (∀ (n : ℕ) (x : F), x ∈ NN p n W ↔ x ∈ W ∧ ∀ i, ‖π x i‖ ≤ InvPrimePow₂ p n) ∧
  (∀ f : LocallyConstant (Lat p (Fin h)) ℂ_[p],
    ∃ g : LocallyConstant F ℂ_[p], ∀ x, g x = if x ∈ W then f (π x) else 0) ∧
  (∀ (f : LocallyConstant (Lat p (Fin h)) ℂ_[p]) (g : LocallyConstant F ℂ_[p]),
    (∀ x, g x = if x ∈ W then f (π x) else 0) → μ f = (W.index : ℂ_[p]) * Q g) ∧
  HasOrderTwoGrowth p μ ∧ FT p μ 1 ∧ Rat p μ ∧ Sc p μ ∧
  (∀ (T : F → F) (Φ : Lat p (Fin h) →ₗ[ℤ_[p]] Lat p (Fin h)), Inv p Q T → Keeps T W →
    (∀ x ∈ W, π (T x) = Φ (π x)) → Inv p μ Φ)

def ExistsAbelianisationChart : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (Q : Dist p F) (W : Subgroup F), IsOpen (W : Set F) →
    Rat p Q → HypPow p Q → HasAbelianisationCoordinates p W → HasOrderTwoGrowthOnCosets p Q W → HasIntegralCharacterTransforms p Q W →
    ∃ (h : ℕ) (π : F → Lat p (Fin h)) (μ : Dist p (Lat p (Fin h))), IsAbelianisationChart p Q W h π μ

def ChartPowersCongruentOne : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (Q : Dist p F) (V : Subgroup F) (h : ℕ)
    (π : F → Lat p (Fin h)) (μ : Dist p (Lat p (Fin h))), Continuous φ → IsOpen (V : Set F) →
    IsAbelianisationChart p Q V h π μ → HasPrincipalUnitEigenvalues p φ V →
    ∃ c : ℕ, ∀ n : ℕ, Keeps (φ ^ p ^ (n + c) : MulAut F) V ∧
      ∃ Ψ : Lat p (Fin h) →ₗ[ℤ_[p]] Lat p (Fin h),
        (∀ x ∈ V, π ((φ ^ p ^ (n + c) : MulAut F) x) = Ψ (π x)) ∧
        ∀ x i, ‖Ψ x i - x i‖ ≤ InvPrimePow₂ p (n + 1)

end
end AbsoluteGrothendieck.SecondMomentDistributions
