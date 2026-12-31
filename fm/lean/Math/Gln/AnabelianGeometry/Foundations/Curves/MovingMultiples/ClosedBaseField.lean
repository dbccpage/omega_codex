import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.Clauses
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem existsClosedFieldOfClasses_of_J5 (hJ5 : J5) : ExistsClosedFieldOfClasses := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC 𝒳 h𝒳
  have h0 := c0_of p K k Ω hp hU
  have htr : ∀ X ∈ 𝒳, Algebra.trdeg K (C.fl X) < Cardinal.aleph0 := fun X hX =>
    lt_of_le_of_lt (hJ5 p K k Ω hp hU C hC ⊥ X X (h𝒳 X hX) (h𝒳 X hX)).2.2.2.2.1
      (Cardinal.natCast_lt_aleph0)
  have hex : ∀ S : Finset C.Dv, S ⊆ 𝒳 → ∃ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L ∧ ∀ X ∈ S, C.fl X ≤ L := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨k0 K k Ω, h0.1, by simp⟩
    | insert X S hX ih =>
      intro hS
      obtain ⟨L, hL, hLS⟩ := ih ((Finset.subset_insert X S).trans hS)
      obtain ⟨L'', hL'', hle, -⟩ := h0.2.2.1 L _ hL.2 (htr X (hS (Finset.mem_insert_self X S)))
      refine ⟨L'', hL'', fun W hW => ?_⟩
      rcases Finset.mem_insert.1 hW with rfl | hW
      · exact le_sup_right.trans hle
      · exact (hLS W hW).trans (le_sup_left.trans hle)
  obtain ⟨L, hL, hLS⟩ := hex 𝒳 (Finset.Subset.refl _)
  exact ⟨L, hL, (h0.2.1 L hL).1, hLS⟩

end PadicSections.G.ThetaVarieties
