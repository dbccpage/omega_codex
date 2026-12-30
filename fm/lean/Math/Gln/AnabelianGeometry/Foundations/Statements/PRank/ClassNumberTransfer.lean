import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part02
import Gln.AnabelianGeometry.Foundations.Statements.PRank.TorsionClassNumbers

namespace PadicSections
namespace G
open PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

def ClassNumbersEqOfBijection : Prop := ∀ (X X' : Type) (τ : Equiv.Perm X) (τ' : Equiv.Perm X') (P0 : X)
  (P0' : X') (Pr : AddSubgroup (X →₀ ℤ)) (Pr' : AddSubgroup (X' →₀ ℤ)) (Q g : ℕ),
  AbstractFrobeniusSetting X τ P0 Pr Q g → AbstractFrobeniusSetting X' τ' P0' Pr' Q g → ∀ e : X ≃ X', (∀ x, e (τ x) = τ' (e x)) →
    ∀ r : ℕ, 1 ≤ r → Nat.card (InvariantDegreeZeroClasses (τ ^ r) Pr) = Nat.card (InvariantDegreeZeroClasses (τ' ^ r) Pr')

def KummerLevelAbstractSetting : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    GeometricKummerRelationProps al z z' → PlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ r : M ka₂ K₂ l, r ^ l ∈ FixedFieldInfDelta H →
    ∃ (X X' : Type) (τ : Equiv.Perm X) (τ' : Equiv.Perm X') (P0 : X) (P0' : X')
      (Pr : AddSubgroup (X →₀ ℤ)) (Pr' : AddSubgroup (X' →₀ ℤ)) (Q g : ℕ),
      AbstractFrobeniusSetting X τ P0 Pr Q g ∧ AbstractFrobeniusSetting X' τ' P0' Pr' Q g ∧
      (∃ e : X ≃ X', ∀ x, e (τ x) = τ' (e x)) ∧
      {x : AbstractPicZero X Pr | 2 • x = 0}.Finite ∧ {x : AbstractPicZero X Pr | (2 ^ 2) • x = 0}.Finite ∧
      {x : AbstractPicZero X' Pr' | 2 • x = 0}.Finite ∧ {x : AbstractPicZero X' Pr' | (2 ^ 2) • x = 0}.Finite ∧
      valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) 2 = Nat.card {x : AbstractPicZero X Pr | 2 • x = 0} ∧
      valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) 2 = Nat.card {x : AbstractPicZero X' Pr' | 2 • x = 0}

end G
end PadicSections
