import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def IsUniformizerKummerDatum (r : ℕ) (W : ValuationSubring A) (τ : GaloisClosureAutGroup E A) (t : E) (s ζ : ℕ → A) :
    Prop :=
  t ≠ 0 ∧
  (∀ e : E, e ≠ 0 → ∃ k : ℤ, W.valuation (algebraMap E A e) = W.valuation (algebraMap E A t) ^ k) ∧
  ∀ N : ℕ, s N ^ (r ^ N) = algebraMap E A t ∧ IsPrimitiveRoot (ζ N) (r ^ N) ∧
    τ (s N) = ζ N * s N

def TameInertiaKummerElementExists (r : ℕ) : Prop :=
  ∀ W : ValuationSubring A, W ≠ ⊤ → ∃ (τ : GaloisClosureAutGroup E A) (t : E) (s ζ : ℕ → A),
    IsInertiaElement τ W ∧ IsProPrimeElement r τ ∧ IsUniformizerKummerDatum E A r W τ t s ζ

def ProInertiaConjugateToPower (r : ℕ) [Fact r.Prime] : Prop :=
  ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ (τ : GaloisClosureAutGroup E A) (t : E) (s ζ : ℕ → A),
    IsInertiaElement τ W → IsProPrimeElement r τ → IsUniformizerKummerDatum E A r W τ t s ζ →
    ∀ x : GaloisClosureAutGroup E A, IsInertiaElement x W → IsProPrimeElement r x → ∃ w : GaloisClosureAutGroup E A, IsInertiaElement w W ∧
      IsProPrimeElement p w ∧ ∃ b : ℤ_[r], IsPadicPow E A r τ (w * x * w⁻¹) b

end G
end PadicSections
