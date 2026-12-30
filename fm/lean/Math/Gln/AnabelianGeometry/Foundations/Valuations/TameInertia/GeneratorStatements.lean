import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.StatementsPrimeToP

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def IsUniformizerAtPlace (W : ValuationSubring A) (t : E) : Prop :=
  t ≠ 0 ∧
  ∀ e : E, e ≠ 0 → ∃ k : ℤ, W.valuation (algebraMap E A e) = W.valuation (algebraMap E A t) ^ k

def ClosurePlaceHasUniformizer : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ → ∃ t : E, IsUniformizerAtPlace E A W t

def InertiaKummerActionOnUniformizerRoots (r : ℕ) : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → r ≠ p → ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ t : E, IsUniformizerAtPlace E A W t →
    ∃ (σ : GaloisClosureAutGroup E A) (s ζ : ℕ → A), IsInertiaElement σ W ∧ ∀ N : ℕ,
      s N ^ (r ^ N) = algebraMap E A t ∧ IsPrimitiveRoot (ζ N) (r ^ N) ∧ σ (s N) = ζ N * s N

def ProPartKeepsRootAction (r : ℕ) : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → r ≠ p → ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ (σ : GaloisClosureAutGroup E A) (t : E)
    (s ζ : ℕ → A), IsInertiaElement σ W → (∀ N : ℕ, s N ^ (r ^ N) = algebraMap E A t ∧
      IsPrimitiveRoot (ζ N) (r ^ N) ∧ σ (s N) = ζ N * s N) →
    ∃ τ : GaloisClosureAutGroup E A, IsInertiaElement τ W ∧ IsProPrimeElement r τ ∧ ∀ N : ℕ, τ (s N) = ζ N * s N

theorem tau_of_parts (r : ℕ) (hU : ClosurePlaceHasUniformizer p ka E A) (hK : InertiaKummerActionOnUniformizerRoots p ka E A r)
    (hR : ProPartKeepsRootAction p ka E A r) : TameKummerElementOfFunctionField p ka E A r := by
  intro hS hrp W hW
  obtain ⟨t, ht⟩ := hU hS W hW
  obtain ⟨σ, s, ζ, hσ, hsN⟩ := hK hS hrp W hW t ht
  obtain ⟨τ, hτI, hτR, hτs⟩ := hR hS hrp W hW σ t s ζ hσ hsN
  exact ⟨τ, t, s, ζ, hτI, hτR, ht.1, ht.2, fun N => ⟨(hsN N).1, (hsN N).2.1, hτs N⟩⟩

end G
end PadicSections
