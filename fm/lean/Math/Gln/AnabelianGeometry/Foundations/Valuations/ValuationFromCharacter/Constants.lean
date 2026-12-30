import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.ConstantSeparation

namespace PadicSections.G.FreeP3Datum

open Polynomial PadicSections.G.P3L

variable (D : FreeP3Datum)

theorem const_mem_ratFuncShiftCarrier (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) (e : D.k0) : (e : D.Om) ∈ D.ratFuncShiftCarrier ht := by
  simpa using (D.eval_mem_ratFuncShiftCarrier H ht (RatFunc.C e)).1

theorem p3_bad (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {u : D.Om} (hu : u ∉ D.ratFuncShiftCarrier ht)
    {c : RatFunc D.k0} (hc : D.eA ht c ∉ D.k) :
    {e0 : D.k0 | D.sourceCharExtendOne (u - D.eO ht c) ≠ D.sourceCharExtendOne (u - e0)}.Finite := by
  have hS1 : {e0 : D.k0 | D.sourceCharExtendOne (u - D.eO ht c) = D.sourceCharExtendOne (e0 - D.eO ht c)}.Subsingleton := by
    intro e1 h1 e2 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [(D.charExtendOne_const_sub_eval_eq_and_ne_one H ht hc e1).1] at h1
    rw [(D.charExtendOne_const_sub_eval_eq_and_ne_one H ht hc e2).1] at h2
    exact D.targetCharExtendOne_const_sub_injective hc (h1.symm.trans h2)
  have hS2 : {e0 : D.k0 | D.sourceCharExtendOne (u - e0) = D.sourceCharExtendOne (e0 - D.eO ht c)}.Subsingleton := by
    intro e1 h1 e2 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    by_contra hne
    have hab : (e1 : D.Om) ≠ e2 := fun h => hne (Subtype.ext h)
    have k21 : D.sourceCharExtendOne ((e2 : D.Om) - e1) = 1 := by
      have := D.sourceCharExtendOne_k0 H ht (e2 - e1)
      simpa using this
    rcases D.p3_pair H ht hu (D.const_mem_ratFuncShiftCarrier H ht e1) (D.const_mem_ratFuncShiftCarrier H ht e2) hab with h | h | h
    · rw [k21, h1, (D.charExtendOne_const_sub_eval_eq_and_ne_one H ht hc e1).1] at h; exact (D.charExtendOne_const_sub_eval_eq_and_ne_one H ht hc e1).2 h
    · rw [k21, h2, (D.charExtendOne_const_sub_eval_eq_and_ne_one H ht hc e2).1] at h; exact (D.charExtendOne_const_sub_eval_eq_and_ne_one H ht hc e2).2 h
    · rw [h1, h2, (D.charExtendOne_const_sub_eval_eq_and_ne_one H ht hc e1).1, (D.charExtendOne_const_sub_eval_eq_and_ne_one H ht hc e2).1] at h
      exact hne (D.targetCharExtendOne_const_sub_injective hc h)
  refine (hS1.finite.union hS2.finite).subset ?_
  intro e0 he
  simp only [Set.mem_ofPred_eq] at he
  have hg := (D.eval_mem_generic_of_targetEval_notMem H ht c hc).1
  have hab : D.eO ht c ≠ (e0 : D.Om) := by
    intro h; apply D.off_set_aux _ hg; rw [h]; exact SetLike.coe_mem _
  rcases D.p3_pair H ht hu (D.eval_mem_ratFuncShiftCarrier H ht c).1 (D.const_mem_ratFuncShiftCarrier H ht e0) hab with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (he h).elim

theorem p3_const (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {u : D.Om} (hu : u ∉ D.ratFuncShiftCarrier ht)
    {c1 c2 : RatFunc D.k0} (h1 : D.eA ht c1 ∉ D.k) (h2 : D.eA ht c2 ∉ D.k) :
    D.sourceCharExtendOne (u - D.eO ht c1) = D.sourceCharExtendOne (u - D.eO ht c2) := by
  have := D.k0_infinite
  obtain ⟨e0, he⟩ := ((D.p3_bad H ht hu h1).union (D.p3_bad H ht hu h2)).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at he
  rw [he.1, he.2]

theorem p3_ident (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {u : D.Om} (hu0 : u ≠ 0)
    (hu : u ∉ D.ratFuncShiftCarrier ht) {c : RatFunc D.k0} (hc : c ≠ 0) :
    D.sourceCharExtendOne (u⁻¹ - D.eO ht c) = D.sourceCharExtendOne (D.eO ht c) * D.sourceCharExtendOne (u - D.eO ht c⁻¹) * (D.sourceCharExtendOne u)⁻¹ := by
  have ha : D.eO ht c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hb : u - D.eO ht c⁻¹ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; apply hu; rw [h]; exact (D.eval_mem_ratFuncShiftCarrier H ht _).1
  have e : u⁻¹ - D.eO ht c = ((-1 : D.k0) : D.Om) * D.eO ht c * (u - D.eO ht c⁻¹) * u⁻¹ := by
    rw [map_inv₀]; push_cast; field_simp; ring
  have hm1 : ((-1 : D.k0) : D.Om) ≠ 0 := by push_cast; exact neg_ne_zero.mpr one_ne_zero
  rw [e, D.sourceCharExtendOne_mul (mul_ne_zero (mul_ne_zero hm1 ha) hb) (inv_ne_zero hu0),
    D.sourceCharExtendOne_mul (mul_ne_zero hm1 ha) hb, D.sourceCharExtendOne_mul hm1 ha, D.sourceCharExtendOne_k0 H ht, D.sourceCharExtendOne_inv hu0, one_mul]

end PadicSections.G.FreeP3Datum
