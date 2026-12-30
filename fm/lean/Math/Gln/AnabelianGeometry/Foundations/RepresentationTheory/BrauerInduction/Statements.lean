import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace BrauerInductionSpan

def IsSumOfNilpotentInduced (G : Type) [Group G] [Finite G] (f : G → ℂ) : Prop :=
  ∃ (n : ℕ) (E : Fin n → Subgroup G) (φ : (i : Fin n) → E i → ℂ),
    (∀ i, Group.IsNilpotent (E i)) ∧ (∀ i, IsVirtualCharacter₂ (φ i)) ∧ ∀ g, f g = ∑ i, inducedClassFunction₂ (E i) (φ i) g

def InIntegralNilpotentInducedSpan (G : Type) [Group G] [Finite G] (f : G → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ) (E : Fin n → Subgroup G) (φ : (i : Fin n) → E i → ℂ),
    (∀ i, IsIntegral ℤ (a i)) ∧ (∀ i, Group.IsNilpotent (E i)) ∧ (∀ i, IsVirtualCharacter₂ (φ i)) ∧
    ∀ g, f g = ∑ i, a i * inducedClassFunction₂ (E i) (φ i) g

def InducedSpanAddClosed : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (f h : G → ℂ), InIntegralNilpotentInducedSpan G f → InIntegralNilpotentInducedSpan G h → InIntegralNilpotentInducedSpan G (f + h)

def InducedSpanContainsZero : Prop := ∀ (G : Type) [Group G] [Finite G], InIntegralNilpotentInducedSpan G 0

def InducedSpanIntegralSmulClosed : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (c : ℂ) (f : G → ℂ), IsIntegral ℤ c → InIntegralNilpotentInducedSpan G f →
    InIntegralNilpotentInducedSpan G (fun g => c * f g)

def InducedSpanMulClosed : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (f h : G → ℂ), InIntegralNilpotentInducedSpan G f → InIntegralNilpotentInducedSpan G h → InIntegralNilpotentInducedSpan G (f * h)

def PClass : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (f : G → ℂ), InIntegralNilpotentInducedSpan G f → ∀ x g : G, f (x * g * x⁻¹) = f g

def InducedSpanContainsCardMultiples : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (f : G → ℂ), (∀ x g : G, f (x * g * x⁻¹) = f g) →
    (∀ g, ∃ z : ℤ, f g = (Nat.card G : ℂ) * z) → InIntegralNilpotentInducedSpan G f

def InducedSpanHasCoprimeValuedMember : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (q : ℕ), q.Prime →
    ∃ ψ : G → ℂ, InIntegralNilpotentInducedSpan G ψ ∧ ∀ y, ∃ z : ℤ, ψ y = z ∧ ¬ (q : ℤ) ∣ z

def InducedSpanIntegerDescent : Prop :=
  ∀ (G : Type) [Group G] [Finite G], InIntegralNilpotentInducedSpan G (fun _ => 1) → IsSumOfNilpotentInduced G (fun _ => 1)

end BrauerInductionSpan
end GreenBrauerCharacters
end G
end PadicSections
