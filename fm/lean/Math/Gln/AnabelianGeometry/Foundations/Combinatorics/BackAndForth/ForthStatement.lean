import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence

namespace PadicSections
namespace G
namespace ForthExtension

open GradedDefinability

def ForthProperty : Prop :=
  ∀ (O : Type) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (Ext : O → O → Prop) (E0 : ℕ → O → O → Prop),
    (∀ j (o o' : O), E0 (j + 1) o o' → E0 j o o') → (∀ o : O, ∃ x, Ext o x) →
    ∀ (m : ℕ) (o o' x : ℕ → O),
      (∀ r, ∀ᶠ i in (U : Filter ℕ), Lev Ext (E0 (m + r)) r (o i) (o' i)) →
      (∀ i, Ext (o i) (x i)) →
      ∃ x' : ℕ → O, (∀ i, Ext (o' i) (x' i)) ∧
        ∀ r, ∀ᶠ i in (U : Filter ℕ), Lev Ext (E0 (m + r)) r (x i) (x' i)

end ForthExtension
end G
end PadicSections
