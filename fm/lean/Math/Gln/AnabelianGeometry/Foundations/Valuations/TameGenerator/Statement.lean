import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

namespace PadicSections
namespace G

variable (p : ℕ) (E A : Type) [Field E] [Field A] [Algebra E A]

def TameInertiaGeneratorOverConstants : Prop :=
  ∀ W : ValuationSubring A, W ≠ ⊤ →
    (∀ (s : Finset A) (t : A),
      t ∈ IntermediateField.adjoin E ({a | IsFrobeniusPeriodicConstant p A a} ∪ (s : Set A)) →
      W.valuation t < 1 →
      (∀ x ∈ IntermediateField.adjoin E ({a | IsFrobeniusPeriodicConstant p A a} ∪ (s : Set A)), x ≠ 0 →
        ∃ n : ℤ, W.valuation x = W.valuation t ^ n) →
      ∃ τ : GaloisClosureAutGroup E A, IsInertiaElement τ W ∧
        (∀ x ∈ IntermediateField.adjoin E ({a | IsFrobeniusPeriodicConstant p A a} ∪ (s : Set A)), τ x = x) ∧
        ∀ N : ℕ, 1 ≤ N → ¬ p ∣ N → ∀ y : A, y ^ N = t → IsPrimitiveRoot (τ y / y) N) ∧
    ∀ g : GaloisClosureAutGroup E A, IsInertiaElement g W → ∀ u : A, u ∈ W → u⁻¹ ∈ W → u ≠ 0 → g u = u →
      ∀ N : ℕ, 1 ≤ N → ¬ p ∣ N → ∀ y : A, y ^ N = u → g y = y

def ParameterExistsOverConstants : Prop :=
  ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ s : Finset A, ∃ t : A,
    t ∈ IntermediateField.adjoin E ({a | IsFrobeniusPeriodicConstant p A a} ∪ (s : Set A)) ∧ W.valuation t < 1 ∧
    ∀ x ∈ IntermediateField.adjoin E ({a | IsFrobeniusPeriodicConstant p A a} ∪ (s : Set A)), x ≠ 0 →
      ∃ n : ℤ, W.valuation x = W.valuation t ^ n

def TameGeneratorOverFunctionField : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → TameInertiaGeneratorOverConstants p E A ∧ ParameterExistsOverConstants p E A

end G
end PadicSections
