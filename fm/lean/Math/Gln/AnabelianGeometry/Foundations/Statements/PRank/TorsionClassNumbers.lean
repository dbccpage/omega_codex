import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement

namespace PadicSections
namespace G
open PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

def ClassNumberNormPowMultiple : Prop := ∀ (X : Type) (τ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ))
  (Q g : ℕ), AbstractFrobeniusSetting X τ P0 Pr Q g → ∀ p : ℕ, p.Prime → {x : AbstractPicZero X Pr | p • x = 0}.Finite →
    {x : AbstractPicZero X Pr | (p ^ 2) • x = 0}.Finite → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, 1 ≤ m → m₀ ∣ m →
      0 < Nat.card (InvariantDegreeZeroClasses (τ ^ m) Pr) ∧ ∃ c : ℕ, ¬ p ∣ c ∧ Nat.card (InvariantDegreeZeroClasses (τ ^ (m * p)) Pr) =
        Nat.card (InvariantDegreeZeroClasses (τ ^ m) Pr) * Nat.card {x : AbstractPicZero X Pr | p • x = 0} * c

def PTorsionCardPrimePow : Prop := ∀ (A : Type) [AddCommGroup A] (p : ℕ), p.Prime →
  {x : A | p • x = 0}.Finite → ∃ a : ℕ, Nat.card {x : A | p • x = 0} = p ^ a

def PTorsionEqOfClassNumbersEq : Prop := ∀ (X X' : Type) (τ : Equiv.Perm X) (τ' : Equiv.Perm X') (P0 : X)
  (P0' : X') (Pr : AddSubgroup (X →₀ ℤ)) (Pr' : AddSubgroup (X' →₀ ℤ)) (Q g : ℕ),
  AbstractFrobeniusSetting X τ P0 Pr Q g → AbstractFrobeniusSetting X' τ' P0' Pr' Q g → ∀ p : ℕ, p.Prime →
    {x : AbstractPicZero X Pr | p • x = 0}.Finite → {x : AbstractPicZero X Pr | (p ^ 2) • x = 0}.Finite →
    {x : AbstractPicZero X' Pr' | p • x = 0}.Finite → {x : AbstractPicZero X' Pr' | (p ^ 2) • x = 0}.Finite →
    (∀ r : ℕ, 1 ≤ r → Nat.card (InvariantDegreeZeroClasses (τ ^ r) Pr) = Nat.card (InvariantDegreeZeroClasses (τ' ^ r) Pr')) →
    Nat.card {x : AbstractPicZero X Pr | p • x = 0} = Nat.card {x : AbstractPicZero X' Pr' | p • x = 0}

end G
end PadicSections
