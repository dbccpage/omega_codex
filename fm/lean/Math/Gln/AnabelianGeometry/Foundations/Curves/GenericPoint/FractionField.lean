import Mathlib

namespace PadicSections
namespace G

theorem isFractionRing_adjoin_of_adjoin_eq_top {k F : Type} [Field k] [Field F] [Algebra k F] (s S : Set F)
    (hS : IntermediateField.adjoin k S = ⊤) (hSs : S ⊆ Algebra.adjoin k s) :
    IsFractionRing (Algebra.adjoin k s) F := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hz : z ∈ IntermediateField.adjoin k s := by
    have : IntermediateField.adjoin k S ≤ IntermediateField.adjoin k s :=
      IntermediateField.adjoin_le_iff.2 fun x hx =>
        IntermediateField.algebra_adjoin_le_adjoin k s (hSs hx)
    rw [hS] at this
    exact this trivial
  obtain ⟨x, hx, y, hy, e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, e⟩

end G
end PadicSections
