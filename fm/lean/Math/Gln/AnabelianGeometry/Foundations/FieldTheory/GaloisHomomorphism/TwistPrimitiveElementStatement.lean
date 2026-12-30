import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace SeparablePrimitiveElement

open Polynomial

def SepPrim : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (L Om : Type) [Field L] [Field Om] [Algebra L Om] [CharP Om p]
    (s : Finset Om), (∀ z ∈ s, IsAlgebraic L z) →
    ∃ (e : ℕ) (α : Om), IsAlgebraic L α ∧
      α ∈ IntermediateField.adjoin L ((fun z => z ^ p ^ e) '' (s : Set Om)) ∧
      ∀ w ∈ IntermediateField.adjoin L ((fun z => z ^ p ^ e) '' (s : Set Om)),
        ∃ P : Polynomial L, w = aeval α P

end SeparablePrimitiveElement
end G
end PadicSections
