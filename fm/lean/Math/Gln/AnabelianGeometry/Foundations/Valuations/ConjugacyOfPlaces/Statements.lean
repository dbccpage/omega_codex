import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.InertiaStatements
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.RankOne

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def FinitePlaceApproximation : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ (M : IntermediateField E A) (W0 : ValuationSubring A)
    (S : Finset (ValuationSubring A)), W0 ≠ ⊤ → (∀ W ∈ S, W ≠ ⊤) →
    (∀ W ∈ S, ∃ x ∈ M, ¬ (x ∈ W0 ↔ x ∈ W)) →
    ∃ y ∈ M, W0.valuation y < 1 ∧ ∀ W ∈ S, W.valuation (y - 1) < 1

def PlacesConjugateSimpleExt : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → ∀ (K : IntermediateField E A) (a : A) (W W' : ValuationSubring A),
    W ≠ ⊤ → W' ≠ ⊤ → (∀ x ∈ K, x ∈ W ↔ x ∈ W') →
    ∃ h : GaloisClosureAutGroup E A, (∀ x ∈ K, h x = x) ∧
      ∀ y ∈ IntermediateField.adjoin E ((K : Set A) ∪ {a}), (y ∈ W' ↔ h y ∈ W)

end G
end PadicSections
