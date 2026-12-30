import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes

noncomputable section

namespace PadicSections
namespace G

def IsWildInertia {C : Type} [Field C] (g : HE.GK C) (w : ValuationSubring (HE.Cl C)) : Prop :=
  HE.InertAt g w ∧ ∀ a : HE.Cl C, a ≠ 0 → w.valuation (g a * a⁻¹ - 1) < 1

def HurwitzAffineLineTameCoversTrivial : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p]
    (N : Subgroup (HE.GK (RatFunc F))), IsClosed (N : Set (HE.GK (RatFunc F))) → N.Normal →
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
      ∀ g, HE.InertAt g w → g ∈ N) →
    (∃ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ ∧ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) ∧
      ∀ g, IsWildInertia g w → g ∈ N) →
    ∀ g : HE.GK (RatFunc F), (∀ x ∈ HE.kSet (K := RatFunc F) p, g x = x) → g ∈ N

def TameRelationAtInfinity : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p]
    (w : ValuationSubring (HE.Cl (RatFunc F))), w ≠ ⊤ → 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
    ∃ ph : HE.GK (RatFunc F), (∀ a, ph a ∈ w ↔ a ∈ w) ∧
      ∀ g, HE.InertAt g w → ∃ π, IsWildInertia π w ∧ ph * g * ph⁻¹ = g ^ Nat.card F * π

end G
end PadicSections
