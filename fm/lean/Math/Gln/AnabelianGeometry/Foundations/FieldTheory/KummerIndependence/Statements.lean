import Mathlib

namespace PadicSections
namespace G

structure KummerUnitHomTrivialOnConstants (k Om D : Type) [Field k] [Field Om] [Algebra k Om] [AddCommGroup D] where
  ka : Omˣ → D
  map_mul : ∀ a b : Omˣ, ka (a * b) = ka a + ka b
  const : ∀ c : k, ∀ h : algebraMap k Om c ≠ 0, ka (Units.mk0 _ h) = 0

variable {k Om D : Type} [Field k] [Field Om] [Algebra k Om] [AddCommGroup D]

def TwoValueLaw (d : KummerUnitHomTrivialOnConstants k Om D) : Prop :=
  ∀ z : Omˣ, ∀ h : (z : Om) - 1 ≠ 0, d.ka z ≠ 0 →
    d.ka (Units.mk0 _ h) = 0 ∨ d.ka (Units.mk0 _ h) = d.ka z

def TwoValueSumLaw (d : KummerUnitHomTrivialOnConstants k Om D) : Prop :=
  ∀ a b : Omˣ, d.ka a ≠ d.ka b → ∃ h : (a : Om) + b ≠ 0,
    d.ka (Units.mk0 _ h) = d.ka a ∨ d.ka (Units.mk0 _ h) = d.ka b

def AlgebraicIndependenceOfUnits (d : KummerUnitHomTrivialOnConstants k Om D) : Prop :=
  ∀ (r : ℕ) (x : Fin r → Omˣ), LinearIndependent ℤ (fun i => d.ka (x i)) →
    AlgebraicIndependent k (fun i => (x i : Om))

def SumLawOfTwoValueLaw : Prop :=
  ∀ (k Om D : Type) [Field k] [Field Om] [Algebra k Om] [AddCommGroup D]
    [NoZeroSMulDivisors ℤ D] (d : KummerUnitHomTrivialOnConstants k Om D), TwoValueLaw d → TwoValueSumLaw d

def IndependenceOfSumLaw : Prop :=
  ∀ (k Om D : Type) [Field k] [Field Om] [Algebra k Om] [AddCommGroup D]
    [NoZeroSMulDivisors ℤ D] (d : KummerUnitHomTrivialOnConstants k Om D), TwoValueSumLaw d → AlgebraicIndependenceOfUnits d

theorem algebraicIndependenceOfUnits_of_leaves (h1 : SumLawOfTwoValueLaw) (h2 : IndependenceOfSumLaw)
    [NoZeroSMulDivisors ℤ D] (d : KummerUnitHomTrivialOnConstants k Om D) (h : TwoValueLaw d) : AlgebraicIndependenceOfUnits d :=
  h2 k Om D d (h1 k Om D d h)

end G
end PadicSections
