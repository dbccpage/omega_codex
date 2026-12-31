import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_push_pow_eq_iterate_push (s : ConstantPreservingAut₃ k F) (n : ℕ) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow s n) V = (HPlace.push s)^[n] V := by
  induction n with
  | zero => exact ConstantPreservingAutPowers.push_one V
  | succ n ih =>
    change HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s n)) V = _
    rw [ConstantPreservingAutPowers.push_mul, ih, Function.iterate_succ_apply']

theorem pic0_mk_eq_mk_iff_sub_mem_prin₂ (a b : DegreeZeroDivisors k F) :
    (QuotientAddGroup.mk a : PicardZero k F) = QuotientAddGroup.mk b ↔ b.1 - a.1 ∈ Prin k F := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
    AddSubgroup.coe_neg, neg_add_eq_sub]

theorem exists_iterate_eq_self_le_card_of_injective (f : HPlace k F → HPlace k F) (hf : Function.Injective f)
    (S : Finset (HPlace k F)) (hS : ∀ V ∈ S, f V ∈ S) (V : HPlace k F) (hV : V ∈ S) :
    ∃ i, 0 < i ∧ i ≤ S.card ∧ f^[i] V = V := by
  have hall : ∀ j : ℕ, f^[j] V ∈ S := by
    intro j
    induction j with
    | zero => exact hV
    | succ j ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have key : ∀ a b : ℕ, a < b → b ≤ S.card → f^[a] V = f^[b] V →
      ∃ i, 0 < i ∧ i ≤ S.card ∧ f^[i] V = V := by
    intro a b hab hb h
    refine ⟨b - a, by omega, by omega, ?_⟩
    apply hf.iterate a
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]
    exact h.symm
  obtain ⟨a, ha, b, hb, hne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (by simp) (f := fun j => f^[j] V)
    (fun j _ => hall j)
  simp only [Finset.mem_range] at ha hb
  rcases Nat.lt_or_gt_of_ne hne with hab | hab
  · exact key a b hab (by omega) h
  · exact key b a hab (by omega) h.symm

end

end O
end PadicSections
