import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace NilpotenceDefinitions

open FrobeniusLevelData

variable (X : FrobeniusLevelData)

def R0 (La : Finset X.A) : Submodule X.Wk X.A :=
  Submodule.span X.Wk {z | ∃ (j : ℕ) (l : X.A), l ∈ La ∧ z = X.Dt.y ^ j * l}

def ThetaIterateSpan (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) (La : Finset X.A) : Submodule X.Wk X.A :=
  Submodule.span X.Wk {z | ∃ (N j : ℕ) (l : X.A), l ∈ La ∧
    z = (X.ThetaOperator₂ n0 x0 0)^[N] (X.EvalAtCoordinate D * X.Dt.y ^ j * l)}

def IsIntegralLiftChoice (La : Finset X.A) (S : X.A) : Prop :=
  (1 : X.A) ∈ R0 X La ∧ (∀ a ∈ R0 X La, ∀ b ∈ R0 X La, a * b ∈ R0 X La) ∧
  (∃ s ∈ R0 X La, S = s ^ (X.q ^ (X.κ - 1))) ∧
  X.red '' (R0 X La : Set X.A) =
    ((integralClosure (Algebra.adjoin X.k {X.red X.Dt.y}) X.K : Subalgebra _ X.K) : Set X.K) ∧
  X.red S ≠ 0 ∧
  (∀ v : ValuationSubring X.K, v ≠ ⊤ → X.red X.Dt.y ∈ v →
    (v.valuation (X.red S) < 1 ↔ X.Cusp v)) ∧
  (∃ m : ℕ, ∃ z ∈ R0 X La, S ^ m = X.Dt.y * z) ∧
  (∀ i, ∃ m : ℕ, S ^ m * X.H i ∈ R0 X La ∧
    S ^ m * (((X.h i)⁻¹ : X.Aˣ) : X.A) ^ (X.q ^ (X.κ - 1)) ∈ R0 X La) ∧
  IsUnit S ∧ ∀ a : X.A, ∃ m : ℕ, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * a ∈ R0 X La

def IntegralLiftChoiceExists : Prop :=
  ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → ∀ n0 x0, X.Good n0 x0 → ∃ (La : Finset X.A) (S : X.A), IsIntegralLiftChoice X La S

def TorOf : Prop :=
  ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → ∀ n0 x0, X.Good n0 x0 → ∀ (La : Finset X.A) (S : X.A), IsIntegralLiftChoice X La S →
    ∀ D : Polynomial X.Wk, X.NzP D → ∀ et ∈ X.NN n0 x0, ∃ j : ℕ, S ^ j * et ∈ ThetaIterateSpan X n0 x0 D La

def NilOf : Prop :=
  ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → ∀ n0 x0, X.Good n0 x0 → ∀ (La : Finset X.A) (S : X.A), IsIntegralLiftChoice X La S →
    ∀ D : Polynomial X.Wk, X.NzP D → ∀ a : X.A, (∃ j : ℕ, S ^ j * a ∈ ThetaIterateSpan X n0 x0 D La) →
      ∃ N : ℕ, (X.ThetaOperator₂ n0 x0 (x0 X.ist))^[N] a ∈ ThetaIterateSpan X n0 x0 D La

theorem glue (h1 : IntegralLiftChoiceExists) (h2 : TorOf) (h3 : NilOf) : FrobeniusLevelData.FiniteThetaAbsorption := by
  intro X hX n0 x0 hG
  obtain ⟨La, S, hC⟩ := h1 X hX n0 x0 hG
  refine ⟨La, fun D hD et het => ?_⟩
  obtain ⟨N, hN⟩ := h3 X hX n0 x0 hG La S hC D hD et (h2 X hX n0 x0 hG La S hC D hD et het)
  have hfix : X.ThetaOperator₂ n0 x0 (x0 X.ist) et = et := het.1
  rw [Function.iterate_fixed hfix] at hN
  exact hN

end NilpotenceDefinitions
end Hzk
end G
end PadicSections
