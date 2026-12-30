import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def ClosurePlacesRankOne : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ x y : A,
    W.valuation x < 1 → y ≠ 0 → ∃ N : ℕ, W.valuation x ^ N < W.valuation y

def FixedPlacesSeparatedByFixedField (r : ℕ) : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ g : GaloisClosureAutGroup E A, IsProPrimeElement r g → ∀ W W' : ValuationSubring A,
    W ≠ ⊤ → W' ≠ ⊤ → FixesValuationSubring g W → FixesValuationSubring g W' →
    (∀ a : A, g a = a → (a ∈ W ↔ a ∈ W')) → W = W'

variable {p ka}

def ProPrimeKummerEigenvector (r : ℕ) : Prop := IsAlgClosed A → r.Prime → (∃ s : ℕ, (r : A) * s = 1) →
  ∀ z : GaloisClosureAutGroup E A, z ≠ 1 → IsProPrimeElement r z →
  ∃ k : ℕ, ∃ ζ y : A, ζ ^ r = 1 ∧ ζ ≠ 1 ∧ (∀ w : A, w ^ r = 1 → z w = w) ∧ y ≠ 0 ∧
    (z ^ (r ^ k)) y = ζ * y

def InvariantRootNearOne (r : ℕ) : Prop := IsAlgClosed A → r.Prime → (∃ s : ℕ, (r : A) * s = 1) →
  ∀ (g : GaloisClosureAutGroup E A) (W : ValuationSubring A), FixesValuationSubring g W → (∀ w : A, w ^ r = 1 → g w = w) →
  ∀ u : A, g u = u → W.valuation (u - 1) < 1 → ∃ t : A, t ^ r = u ∧ g t = t

end G
end PadicSections
