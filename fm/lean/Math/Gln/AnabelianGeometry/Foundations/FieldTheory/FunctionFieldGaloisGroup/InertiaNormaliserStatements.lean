import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G

variable (p : ℕ) (E : Type) [Field E]

def PowerConjugateInInertia (r : ℕ) [Fact r.Prime] : Prop :=
  ∀ x y : HE.GK E, x ∈ HE.barPart (K := E) p ⊤ → x ≠ 1 → HE.IsProLElement r x →
    ∀ a : ℤ_[r], IsUnit a → (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 1) → IsConjugateAdicPower r x y a →
      ∃ w : ValuationSubring (HE.Cl E), w ≠ ⊤ ∧ HE.InertAt x w

def ProPrimeFixesAtMostOnePlace (r : ℕ) : Prop :=
  ∀ z : HE.GK E, z ≠ 1 → HE.IsProLElement r z → ∀ w w' : ValuationSubring (HE.Cl E), w ≠ ⊤ → w' ≠ ⊤ →
    (∀ a, z a ∈ w ↔ a ∈ w) → (∀ a, z a ∈ w' ↔ a ∈ w') → w = w'

def NormalizerFixesFixedPlaces (r : ℕ) [Fact r.Prime] : Prop :=
  ∀ z : HE.GK E, z ≠ 1 → HE.IsProLElement r z → ∀ w : ValuationSubring (HE.Cl E), w ≠ ⊤ →
    (∀ a, z a ∈ w ↔ a ∈ w) → ∀ (y : HE.GK E) (c : ℤ_[r]), IsConjugateAdicPower r z y c →
      ∀ a, y a ∈ w ↔ a ∈ w

def CentralizerFixesFixedPlaces (r : ℕ) : Prop :=
  ∀ z : HE.GK E, z ≠ 1 → HE.IsProLElement r z → ∀ w : ValuationSubring (HE.Cl E), w ≠ ⊤ →
    (∀ a, z a ∈ w ↔ a ∈ w) → ∀ y : HE.GK E, Commute y z → ∀ a, y a ∈ w ↔ a ∈ w

end G
end PadicSections
