import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

section UnramifiedTowerRestriction

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def inertiaClosureSubgroup {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Subgroup (towerGaloisGroup₂ k L A l S) :=
  (Subgroup.closure (⋃ I ∈ towerInertiaGroupsOverSet l S, ((I ⊓ H : Subgroup (towerGaloisGroup₂ k L A l S)) : Set _))).topologicalClosure

end UnramifiedTowerRestriction

def RestrictionToUnramifiedTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      letI := layerAmbientAlgebra H
      IsFunField k (towerLayerField H) ∧ Algebra.IsAlgebraic (towerLayerField H) A ∧
      (∀ y : A, y ∈ twT k (towerLayerField H) A l ∅ → y ∈ twT k L A l S) ∧
      ∃ r : H →* towerGaloisGroup₂ k (towerLayerField H) A l ∅, Continuous r ∧ Function.Surjective r ∧
        (∀ (g : H) (y : A) (h₁ : y ∈ twT k (towerLayerField H) A l ∅) (h₂ : y ∈ twT k L A l S),
          ((r g ⟨y, h₁⟩ : twT k (towerLayerField H) A l ∅) : A) = (g : towerGaloisGroup₂ k L A l S) ⟨y, h₂⟩) ∧
        ∀ g : H, r g = 1 ↔ (g : towerGaloisGroup₂ k L A l S) ∈ inertiaClosureSubgroup H

def FrobeniusRestrictsToUnramifiedTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
      (∀ y : twT k L A l S, y ∈ IntermediateField.fixedField H ↔
        ph y ∈ IntermediateField.fixedField H) →
      letI := layerConstantAlgebra H
      letI := layerAmbientAlgebra H
      ∃ phH : twT k (towerLayerField H) A l ∅ ≃+* twT k (towerLayerField H) A l ∅, twFrob Q phH ∧
        ∀ (y : A) (h₁ : y ∈ twT k (towerLayerField H) A l ∅) (h₂ : y ∈ twT k L A l S),
          ((phH ⟨y, h₁⟩ : twT k (towerLayerField H) A l ∅) : A) = ph ⟨y, h₂⟩

end G
end PadicSections

end
