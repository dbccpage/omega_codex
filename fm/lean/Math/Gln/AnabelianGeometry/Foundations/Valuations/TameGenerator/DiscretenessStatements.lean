import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.InertiaStatements
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.GeneratorStatements

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def UniformizerStaysParameter : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ t : E, IsUniformizerAtPlace E A W t →
    W.valuation (algebraMap E A t) < 1 →
    ∀ x ∈ ConstantsAdjoinFinset p E A ∅, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation (algebraMap E A t) ^ n

def ParameterAfterFiniteAdjoin : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ (s : Finset A) (t0 : A),
    t0 ∈ ConstantsAdjoinFinset p E A ∅ → W.valuation t0 < 1 →
    (∀ x ∈ ConstantsAdjoinFinset p E A ∅, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t0 ^ n) →
    ∃ t : A, t ∈ ConstantsAdjoinFinset p E A s ∧ W.valuation t < 1 ∧
      ∀ x ∈ ConstantsAdjoinFinset p E A s, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t ^ n

end G
end PadicSections
