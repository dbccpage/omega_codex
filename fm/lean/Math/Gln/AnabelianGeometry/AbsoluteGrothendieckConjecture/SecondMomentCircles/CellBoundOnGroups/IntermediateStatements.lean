import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.GeneratedSubgroup

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def chartAnnihilatingPolynomial : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (φ : MulAut F) (Q : Dist p F) (V : Subgroup F)
    (h : ℕ) (π : F → Lat p (Fin h)) (μ : Dist p (Lat p (Fin h))) (V' : Subgroup F) (h' : ℕ)
    (π' : F → Lat p (Fin h')) (μ' : Dist p (Lat p (Fin h'))) (w : F) (k m c : ℕ)
    (S : Finset ℤ_[p]) (Φ : Module.End ℤ_[p] (Lat p (Fin h'))),
    Continuous φ → IsAbelianisationChart p Q V h π μ → IsAbelianisationChart p Q V' h' π' μ' → w ∈ V →
    V' = Subgroup.closure ({w} ∪ NN p k V) → k ≤ m →
    Keeps (φ ^ p ^ (m + c) : MulAut F) V → Keeps (φ ^ p ^ (m + c) : MulAut F) V' →
    (∀ lam, IsHom p (LevelKernelClosure p m V) lam → ∀ x ∈ NN p m V,
      (aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] (φ ^ p ^ (m + c) : MulAut F) :
        Module.End ℤ_[p] (F → ℤ_[p])) (∏ v ∈ S, (X - C v))) lam x = 0) →
    (∀ x ∈ V', π' ((φ ^ p ^ (m + c) : MulAut F) x) = Φ (π' x)) →
    aeval Φ (∏ v ∈ S, (X - C v)) = 0

def chartConjugationThroughQuotient : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (Q : Dist p F) (V V' : Subgroup F) (h' : ℕ)
    (π' : F → Lat p (Fin h')) (μ' : Dist p (Lat p (Fin h'))),
    IsAbelianisationChart p Q V' h' π' μ' → V' ≤ V → ∀ [(V'.subgroupOf V).Normal],
    ∃ ρ : (↥V ⧸ V'.subgroupOf V) →* Module.End ℤ_[p] (Lat p (Fin h')),
      ∀ (g : V) (x : F), x ∈ V' →
        ρ (g : ↥V ⧸ V'.subgroupOf V) (π' x) = π' ((g : F) * x * (g : F)⁻¹)

def cosetUnionMassFormula : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (Q : Dist p F) (V : Subgroup F) (h : ℕ) (π : F → Lat p (Fin h)) (μ : Dist p (Lat p (Fin h))),
    HypPow p Q → IsOpen (V : Set F) → IsAbelianisationChart p Q V h π μ →
    ∀ (k : ℕ) (w : F), 2 ≤ k → w ∈ V → (∃ i, ‖π w i‖ = 1) →
    ∀ fU g : LocallyConstant F ℂ_[p],
      IsInd p fU {x | x ∈ V ∧ ∃ β ∈ U2 p, ∀ i, ‖π x i - β * π w i‖ ≤ InvPrimePow₂ p k} →
      IsInd p g {x | w⁻¹ * x ∈ NN p k V} →
      Q fU = (p : ℂ_[p]) ^ (k - 2) * Q g

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
