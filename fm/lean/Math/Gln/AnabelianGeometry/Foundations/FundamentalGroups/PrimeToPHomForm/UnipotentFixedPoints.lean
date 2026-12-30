import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open B

def UnipotentPowerFixedPoints : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ) [Fact p.Prime] (ph : AddAut A),
    (∀ x : A, ∃ c : ℕ, p ^ c • x = 0) → (∀ x : A, p • x = 0 → ph x = x) →
    ∀ j : ℕ, ¬ p ∣ j → ∀ x : A, (⇑ph)^[j] x = x → ph x = x

def EffectiveDivisorAvoidingClasses : Prop :=
  ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 1 ≤ g →
    ∀ E : Finset (Pic k F), (∀ x ∈ E, x ≠ 0 ∧ ∃ D : HDiv k F, D.deg = 0 ∧ (QuotientAddGroup.mk D : Pic k F) = x) →
    2 * g * (E.card : ℤ) < ({V : HPlace k F | V.deg = 1}.ncard : ℤ) →
    ∃ D : HDiv k F, 0 ≤ D ∧ D.deg = g - 1 ∧
      ∀ x ∈ E, ∀ D' : HDiv k F, 0 ≤ D' → (QuotientAddGroup.mk D' : Pic k F) ≠ (QuotientAddGroup.mk D : Pic k F) + x

end G
end PadicSections
