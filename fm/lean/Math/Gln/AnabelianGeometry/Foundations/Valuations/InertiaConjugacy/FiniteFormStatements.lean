import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.Statements

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def WildInertiaNormalSubgroup : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ →
    IsWildInertiaElement W (1 : GaloisClosureAutGroup E A) ∧
    (∀ u v : GaloisClosureAutGroup E A, IsWildInertiaElement W u → IsWildInertiaElement W v → IsWildInertiaElement W (u * v)) ∧
    (∀ u : GaloisClosureAutGroup E A, IsWildInertiaElement W u → IsWildInertiaElement W u⁻¹) ∧
    (∀ g u : GaloisClosureAutGroup E A, IsInertiaElement g W → IsWildInertiaElement W u → IsWildInertiaElement W (g * u * g⁻¹))

def InertiaCommutatorIsWild : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ →
    ∀ g h : GaloisClosureAutGroup E A, IsInertiaElement g W → IsInertiaElement h W → IsWildInertiaElement W (g * h * g⁻¹ * h⁻¹)

def FiniteLevelInertiaDetection (r : ℕ) [Fact r.Prime] : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → r ≠ p → ∀ W : ValuationSubring A, W ≠ ⊤ →
    ∀ (τ : GaloisClosureAutGroup E A) (t : E) (s ζ : ℕ → A), IsInertiaElement τ W → IsUniformizerKummerDatum E A r W τ t s ζ →
    ∀ (T₀ : Finset A) (M₀ : ℕ), ∃ (T : Finset A) (M : ℕ), T₀ ⊆ T ∧ M₀ ≤ M ∧
      (∀ g : GaloisClosureAutGroup E A, ∀ a ∈ T, g a ∈ T) ∧
      ∀ g : GaloisClosureAutGroup E A, IsInertiaElement g W → g (s M) = s M →
        (∃ (k : ℕ) (u : GaloisClosureAutGroup E A), IsWildInertiaElement W u ∧ ∀ a ∈ T, (g ^ (r ^ k)) a = u a) →
        ∃ u : GaloisClosureAutGroup E A, IsWildInertiaElement W u ∧ ∀ a ∈ T, g a = u a

end G
end PadicSections
