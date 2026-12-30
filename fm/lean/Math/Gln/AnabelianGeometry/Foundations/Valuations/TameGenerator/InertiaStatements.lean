import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.Statement

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

abbrev ConstantsAdjoinFinset (s : Finset A) : IntermediateField E A :=
  IntermediateField.adjoin E ({a | IsFrobeniusPeriodicConstant p A a} ∪ (s : Set A))

abbrev PrimeToPRadicalField (F : IntermediateField E A) (t : A) : IntermediateField E A :=
  IntermediateField.adjoin E ((F : Set A) ∪ {y | ∃ N : ℕ, 1 ≤ N ∧ ¬ p ∣ N ∧ y ^ N = t})

def FixesPlaceAndConstantsInInertia : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ g : GaloisClosureAutGroup E A, FixesValuationSubring g W →
    (∀ a : A, IsFrobeniusPeriodicConstant p A a → g a = a) → IsInertiaElement g W

def ParameterKummerAutExists : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ (s : Finset A) (t : A),
    t ∈ ConstantsAdjoinFinset p E A s → W.valuation t < 1 →
    (∀ x ∈ ConstantsAdjoinFinset p E A s, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t ^ n) →
    ∃ σ : GaloisClosureAutGroup E A, (∀ x ∈ ConstantsAdjoinFinset p E A s, σ x = x) ∧
      ∀ N : ℕ, 1 ≤ N → ¬ p ∣ N → ∀ y : A, y ^ N = t → IsPrimitiveRoot (σ y / y) N

def PlaceUniqueOverRadicalField : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ W W' : ValuationSubring A, W ≠ ⊤ → W' ≠ ⊤ → ∀ (s : Finset A) (t : A),
    t ∈ ConstantsAdjoinFinset p E A s → W.valuation t < 1 →
    (∀ x ∈ ConstantsAdjoinFinset p E A s, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t ^ n) →
    (∀ x ∈ ConstantsAdjoinFinset p E A s, x ∈ W ↔ x ∈ W') →
    ∀ x ∈ PrimeToPRadicalField p E A (ConstantsAdjoinFinset p E A s) t, x ∈ W ↔ x ∈ W'

def PlacesConjugateOverIntermediate : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ (L : IntermediateField E A) (W W' : ValuationSubring A), W ≠ ⊤ →
    W' ≠ ⊤ → (∀ x ∈ L, x ∈ W ↔ x ∈ W') →
    ∃ h : GaloisClosureAutGroup E A, (∀ x ∈ L, h x = x) ∧ ValuationSubringImage h W' = W

end G
end PadicSections
