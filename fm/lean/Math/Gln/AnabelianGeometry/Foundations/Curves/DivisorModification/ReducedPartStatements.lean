import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Statements

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def GoodPairClassInvariance (p l n : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ A B D D₂ : HDiv k F, D - D₂ ∈ Prin k F →
      (NoExactFormTriple p l n A B D ↔ NoExactFormTriple p l n A B D₂) ∧ (WTh p D ↔ WTh p D₂) ∧
        (HasNoGoodReducedPair p l n D ↔ HasNoGoodReducedPair p l n D₂)

def ExactFormRemoveReducedPart (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ D R : HDiv k F, (∀ V, R V = 0 ∨ R V = 1) →
      (HasExactFormDivisorGe ((p : ℤ) • D - R) ↔ WTh p D)

def GoodPairDeleteCommonPart (p l n : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ A₁ B₁ C D : HDiv k F, (∀ V, C V = 0 ∨ (C V = 1 ∧ A₁ V = 0 ∧ B₁ V = 0)) →
      (NoExactFormTriple p l n (A₁ + C) (B₁ + C) D ↔ NoExactFormTriple p l n A₁ B₁ D)

def DivisorMovingLemma (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ g : ℤ, IsGenus k F g →
    ∀ (D : HDiv k F) (Z : Finset (HPlace k F)), ∃ D' : HDiv k F, D - D' ∈ Prin k F ∧ ∀ V ∈ Z, D' V = 0

end G
end PadicSections
