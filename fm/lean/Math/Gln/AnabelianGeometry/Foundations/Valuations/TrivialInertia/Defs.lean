import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical Polynomial

def AutomorphismRootOfUnityEigenvector : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (m : ℕ) (ζ₀ : K), IsPrimitiveRoot ζ₀ m →
    (m : K) ≠ 0 → ∀ σ : E ≃ₐ[K] E, ∀ x : E, (σ ^ m) x = x → σ x ≠ x →
    ∃ (ζ : K) (y : E), y ≠ 0 ∧ ζ ≠ 1 ∧ ζ ^ m = 1 ∧ σ y = algebraMap K E ζ * y

def FunctionFieldTwoElementsDependent : Prop :=
  ∀ (k₁ L E : Type) [Field k₁] [Field L] [Field E] [Algebra k₁ L] [Algebra L E] [Algebra k₁ E]
    [IsScalarTower k₁ L E], IsFunField k₁ L → Algebra.IsAlgebraic L E → ∀ z y : E,
    Transcendental k₁ z → ∃ Q : (k₁[X])[X], Q ≠ 0 ∧ Q.eval₂ (aeval z).toRingHom y = 0

def ConstantReductionValueOfConstant : Prop :=
  ∀ (k₁ E : Type) [Field k₁] [Field E] [Algebra k₁ E], IsAlgClosed k₁ →
    ∀ (O : ValuationSubring k₁) (W : ValuationSubring E) (z y : E),
    W.comap (algebraMap k₁ E) = O → z ∈ W → (∀ c ∈ O, W.valuation (z - algebraMap k₁ E c) = 1) →
    y ≠ 0 → ∀ Q : (k₁[X])[X], Q ≠ 0 → Q.eval₂ (aeval z).toRingHom y = 0 →
    ∃ a : k₁, W.valuation y = W.valuation (algebraMap k₁ E a)

def RootOfUnityResidueNeOne : Prop :=
  ∀ (k₁ : Type) [Field k₁] (p : ℕ), p.Prime → CharP k₁ p → ∀ (O : ValuationSubring k₁)
    (m : ℕ) (ζ : k₁), ζ ^ m = 1 → ζ ≠ 1 → ¬ p ∣ m → O.valuation (ζ - 1) = 1

end G
end PadicSections
