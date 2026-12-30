import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem fixedField_le_fixedField_stabilizer₂ {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l))
    (y : M ka K l) : FixedFieldInfDelta H ≤ FixedFieldInfDelta (stabIn H y) := by
  intro x hx g
  exact hx ⟨g.1, ⟨g.2.1.1, g.2.2⟩⟩

def TStepDegLeaf : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ), l.Prime →
    (l : ka) ≠ 0 → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ (y : M ka K l) (h : FixedFieldInfDelta H), y ^ l = (h : M ka K l) →
        (¬ ∃ c : FixedFieldInfDelta H, c ^ l = h) →
        Module.finrank (FixedFieldInfDelta H) (IntermediateField.extendScalars (fixedField_le_fixedField_stabilizer₂ H y)) = l

def TFrobLeaf : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ),
    IsFunField ka K → ∃ φ : Gal ka K l, ActsAs ka K l φ 1

def TAutLeaf : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ),
    IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
    ∀ g : Gal ka K l, conjSub g (H ⊓ Delta ka K l) = H ⊓ Delta ka K l →
    ∀ (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)], TIsConst H k →
      ∃ s : ConstantPreservingAut₃ k (FixedFieldInfDelta H), (∀ x : FixedFieldInfDelta H, ((s.σ x : FixedFieldInfDelta H) : M ka K l) = g x) ∧
        ∀ (V : ValuationSubring (M ka K l)) (P : HPlace k (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (HPlace.push s P).1 = restrictValuationSubring (FixedFieldInfDelta H) (galoisImageValuationSubring g V)

def FrobeniusPowerFixesPlace : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l p d : ℕ), p.Prime →
    CharP ka p → Nat.card ka = p ^ d → IsFunField ka K →
    ∀ H : Subgroup (Gal ka K l), IsOpenSub H → ∀ g ∈ H, ∀ s : ℕ, 1 ≤ s → ActsAs ka K l g s →
    ∀ (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)], TIsConst H k → ∀ P : HPlace k (FixedFieldInfDelta H),
      ∃ m : ℕ, 1 ≤ m ∧ ∀ j : ℕ, 1 ≤ j → m ∣ j →
        ∃ o : O.FrobeniusModel p k (FixedFieldInfDelta H), o.s = d * s * j ∧
          (∀ x : FixedFieldInfDelta H, ((o.pi.σ x : FixedFieldInfDelta H) : M ka K l) = (g ^ j) x) ∧ o.P0 = P

def TCoverLeaf : Prop :=
  ∀ (ka K : Type) [Finite ka] [Field K] (l : ℕ) (H : Subgroup (Gal ka K l)), IsOpenSub H →
    ∀ xs : Finset (M ka K l), ∃ H₂ : Subgroup (Gal ka K l), IsOpenSub H₂ ∧ H₂.Normal ∧
      H₂ ≤ H ∧ ∀ x ∈ xs, ∀ g ∈ H₂, g x = x

end G
end PadicSections

end
