import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.Independence

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem BOrdNewP_main : NewFormIffZeroComponent := by
  intro l k F E _ _ _ _ _ _ _ _ _ hl hl2 hF hE c t ht r G hr hinj
  have hmem : ∀ j < l, r j ≠ 0 → c.y ^ r j • pull E (G j • dd (k := k) t) ∈ c.newForms :=
    fun j hj h0 => Submodule.subset_span
      ⟨r j, Nat.pos_of_ne_zero h0, hr j hj, G j • dd (k := k) t, rfl⟩
  constructor
  · intro hS j hj hj0
    have hsplit : (∑ i ∈ Finset.range l, c.y ^ r i • pull E (G i • dd (k := k) t)) =
        c.y ^ r j • pull E (G j • dd (k := k) t) +
        ∑ i ∈ (Finset.range l).erase j, c.y ^ r i • pull E (G i • dd (k := k) t) :=
      (Finset.add_sum_erase _ _ (Finset.mem_range.2 hj)).symm
    have hrest : (∑ i ∈ (Finset.range l).erase j, c.y ^ r i • pull E (G i • dd (k := k) t))
        ∈ c.newForms := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' := Finset.mem_erase.1 hi
      have hil : i < l := Finset.mem_range.1 hi'.2
      refine hmem i hil fun h0 => hi'.1 ?_
      exact hinj (Finset.mem_coe.2 hi'.2) (Finset.mem_coe.2 (Finset.mem_range.2 hj))
        (h0.trans hj0.symm)
    have hp : pull E (G j • dd (k := k) t) ∈ c.newForms := by
      have := Submodule.sub_mem _ hS hrest
      rw [hsplit, add_sub_cancel_right, hj0, pow_zero, one_smul] at this
      exact this
    have h0 := BSplitI_main 2 l k F E Nat.prime_two hl hl2 hF hE c _ hp
    rcases smul_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd h ht
  · intro hG
    refine Submodule.sum_mem _ fun j hj => ?_
    have hjl := Finset.mem_range.1 hj
    by_cases h0 : r j = 0
    · rw [hG j hjl h0, zero_smul, map_zero, smul_zero]; exact Submodule.zero_mem _
    · exact hmem j hjl h0

end G
end PadicSections
