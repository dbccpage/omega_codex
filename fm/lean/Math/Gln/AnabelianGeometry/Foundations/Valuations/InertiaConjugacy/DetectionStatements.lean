import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.FiniteFormStatements

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def TameInertiaDetection (r : ℕ) [Fact r.Prime] : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → r ≠ p → ∀ W : ValuationSubring A, W ≠ ⊤ →
    ∀ (τ : GaloisClosureAutGroup E A) (t : E) (s ζ : ℕ → A), IsInertiaElement τ W → IsUniformizerKummerDatum E A r W τ t s ζ →
    ∀ a : A, ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∀ h : GaloisClosureAutGroup E A, IsInertiaElement h W → IsProPrimeElement r h →
      h (s M) = s M → h a = a

def ProPInertiaIsWild : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ →
    ∀ u : GaloisClosureAutGroup E A, IsInertiaElement u W → IsProPrimeElement p u → IsWildInertiaElement W u

end G
end PadicSections
