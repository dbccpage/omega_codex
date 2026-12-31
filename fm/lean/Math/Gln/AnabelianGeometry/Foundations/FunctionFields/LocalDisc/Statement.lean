import Mathlib

namespace PadicSections
namespace H

def RootOfUnitySubOnePowCongrNegPrime : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (ζ : ℂ_[q]), IsPrimitiveRoot ζ q →
    ‖(ζ - 1) ^ (q - 1) + (q : ℂ_[q])‖ ≤ ‖(q : ℂ_[q]) * (ζ - 1)‖

def KummerPolynomialCoeffReduction : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (ζ : ℂ_[q]), IsPrimitiveRoot ζ q → ∀ k : ℕ, 1 ≤ k → k < q →
    ‖(q.choose k : ℂ_[q]) * (ζ - 1) ^ k / (ζ - 1) ^ q + (if k = 1 then 1 else 0)‖ < 1

def ArtinSchreierCurveSymmetries : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [CharP k q] (s ta a c r : k),
    a ^ q = a → c ^ q = c → r ^ 2 = c →
    (s + a) ^ q - (s + a) = s ^ q - s ∧
    (c * s) ^ q - c * s - (r * ta) ^ 2 = c * (s ^ q - s - ta ^ 2) ∧
    r ^ (q ^ 2) = r ∧
    (s ^ (q ^ 2)) ^ q - s ^ (q ^ 2) - (ta ^ (q ^ 2)) ^ 2 = (s ^ q - s - ta ^ 2) ^ (q ^ 2)

def ArtinSchreierRingIsDomain : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [CharP k q], q ≠ 2 →
    IsDomain (AdjoinRoot (Polynomial.X ^ q - Polynomial.X - Polynomial.C (Polynomial.X ^ 2) :
      Polynomial (Polynomial k)))

def EigenvalueMultiplicityOne : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ζ : K) (T : V →ₗ[K] V) (B : (ZMod q)ˣ → (V →ₗ[K] V)),
    IsPrimitiveRoot ζ q → Module.finrank K V = q - 1 → T ^ q = 1 →
    LinearMap.ker (T - 1) = ⊥ → (∀ c, ∃ B' : V →ₗ[K] V, B' * B c = 1 ∧ B c * B' = 1) →
    (∀ c : (ZMod q)ˣ, B c * T = T ^ (c : ZMod q).val * B c) →
    ∀ a : ℕ, 0 < a → a < q → Module.finrank K (Module.End.eigenspace T (ζ ^ a)) = 1

def CommutingOperatorIsScalar : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ζ : K) (T : V →ₗ[K] V) (B : (ZMod q)ˣ → (V →ₗ[K] V)) (F : V →ₗ[K] V),
    IsPrimitiveRoot ζ q → Module.finrank K V = q - 1 → T ^ q = 1 →
    LinearMap.ker (T - 1) = ⊥ → (∀ c, ∃ B' : V →ₗ[K] V, B' * B c = 1 ∧ B c * B' = 1) →
    (∀ c : (ZMod q)ˣ, B c * T = T ^ (c : ZMod q).val * B c) →
    (∀ a : ℕ, 0 < a → a < q → Module.finrank K (Module.End.eigenspace T (ζ ^ a)) = 1) →
    F * T = T * F → (∀ c, F * B c = B c * F) → ∃ l : K, F = l • (1 : V →ₗ[K] V)

end H
end PadicSections
