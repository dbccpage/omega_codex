import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.StatementsPrimeToP

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

variable {E A} in
def IsWildInertiaElement (W : ValuationSubring A) (g : GaloisClosureAutGroup E A) : Prop :=
  IsInertiaElement g W ∧ ∀ a : A, a ≠ 0 → W.valuation (g a * a⁻¹ - 1) < 1

def InertiaKummerExponent (r : ℕ) [Fact r.Prime] : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → r ≠ p → ∀ W : ValuationSubring A, W ≠ ⊤ →
    ∀ (τ : GaloisClosureAutGroup E A) (t : E) (s ζ : ℕ → A), IsInertiaElement τ W → IsUniformizerKummerDatum E A r W τ t s ζ →
    ∀ x : GaloisClosureAutGroup E A, IsInertiaElement x W →
      ∃ b : ℤ_[r], ∀ N : ℕ, x (s N) = ζ N ^ PadicInt.appr b N * s N

def WildConjugacyToKummerPowerOnFinsets (r : ℕ) [Fact r.Prime] : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → r ≠ p → ∀ W : ValuationSubring A, W ≠ ⊤ →
    ∀ (τ : GaloisClosureAutGroup E A) (t : E) (s ζ : ℕ → A),
    IsInertiaElement τ W → IsProPrimeElement r τ → IsUniformizerKummerDatum E A r W τ t s ζ →
    ∀ x : GaloisClosureAutGroup E A, IsInertiaElement x W → IsProPrimeElement r x →
    ∀ b : ℤ_[r], (∀ N : ℕ, x (s N) = ζ N ^ PadicInt.appr b N * s N) →
    ∀ S : Finset (A × ℕ), ∃ u : GaloisClosureAutGroup E A, IsWildInertiaElement W u ∧
      ∀ i ∈ S, (τ ^ (r ^ i.2)) i.1 = i.1 → x (u i.1) = u ((τ ^ PadicInt.appr b i.2) i.1)

def WildInertiaCompactness : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ (W : ValuationSubring A) (x : GaloisClosureAutGroup E A) (D : Set (A × ℕ))
    (c : A × ℕ → A),
    (∀ S : Finset (A × ℕ), ∃ u : GaloisClosureAutGroup E A, IsWildInertiaElement W u ∧
      ∀ i ∈ S, i ∈ D → x (u i.1) = u (c i)) →
    ∃ u : GaloisClosureAutGroup E A, IsWildInertiaElement W u ∧ ∀ i ∈ D, x (u i.1) = u (c i)

def WildInertiaIsProP : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ →
    ∀ g : GaloisClosureAutGroup E A, IsWildInertiaElement W g → IsProPrimeElement p g

end G
end PadicSections
