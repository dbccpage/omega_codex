import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.ExtendedCharacter

namespace PadicSections.G.FreeP3Datum

open Polynomial PadicSections.G.P3L

variable (D : FreeP3Datum)

theorem p3_memSub (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {x : D.Om} :
    x ∈ D.ratFuncShiftSubring H ht ↔ x ∈ D.ratFuncShiftCarrier ht := Iff.rfl

theorem p3_pair (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {u : D.Om} (hu : u ∉ D.ratFuncShiftCarrier ht)
    {a b : D.Om} (ha : a ∈ D.ratFuncShiftCarrier ht) (hb : b ∈ D.ratFuncShiftCarrier ht) (hab : a ≠ b) :
    D.sourceCharExtendOne (u - a) = D.sourceCharExtendOne (b - a) ∨ D.sourceCharExtendOne (u - b) = D.sourceCharExtendOne (b - a) ∨
      D.sourceCharExtendOne (u - a) = D.sourceCharExtendOne (u - b) := by
  have hua : u - a ≠ 0 := fun h => hu (by rw [sub_eq_zero] at h; rw [h]; exact ha)
  have hub : u - b ≠ 0 := fun h => hu (by rw [sub_eq_zero] at h; rw [h]; exact hb)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hz : (u - a) / (b - a) ∉ D.GG := by
    intro hz
    apply hu
    rw [← D.p3_memSub H ht] at ha hb ⊢
    have h1 := (D.mem_ratFuncShiftCarrier_of_generic H ht hz).1
    rw [← D.p3_memSub H ht] at h1
    have := (D.ratFuncShiftSubring H ht).add_mem ha ((D.ratFuncShiftSubring H ht).mul_mem ((D.ratFuncShiftSubring H ht).sub_mem hb ha) h1)
    convert this using 1
    field_simp
    ring
  have hz0 : (u - a) / (b - a) ≠ 0 := div_ne_zero hua hba
  have hz1 : (u - a) / (b - a) - 1 = (u - b) / (b - a) := by field_simp; ring
  have hz10 : (u - a) / (b - a) - 1 ≠ 0 := by rw [hz1]; exact div_ne_zero hub hba
  have k1 : D.sourceCharExtendOne ((u - a) / (b - a)) = D.sourceCharExtendOne (u - a) / D.sourceCharExtendOne (b - a) := D.sourceCharExtendOne_div hua hba
  have k2 : D.sourceCharExtendOne ((u - a) / (b - a) - 1) = D.sourceCharExtendOne (u - b) / D.sourceCharExtendOne (b - a) := by
    rw [hz1]; exact D.sourceCharExtendOne_div hub hba
  by_cases hk : D.sourceCharExtendOne ((u - a) / (b - a)) = 1
  · left; rw [k1] at hk; exact div_eq_one.mp hk
  · rcases D.p3_p0 H hz hz0 hz10 hk with h | h
    · right; left; rw [k2] at h; exact div_eq_one.mp h
    · right; right; rw [k1, k2] at h; exact (div_left_inj.mp h).symm

theorem charExtendOne_const_sub_eval_eq_and_ne_one (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {c : RatFunc D.k0} (hc : D.eA ht c ∉ D.k)
    (e0 : D.k0) : D.sourceCharExtendOne ((e0 : D.Om) - D.eO ht c) = D.targetCharExtendOne ((D.io e0 : D.A) - D.eA ht c) ∧
      D.targetCharExtendOne ((D.io e0 : D.A) - D.eA ht c) ≠ 1 := by
  have hne : RatFunc.C e0 - c ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    apply hc; rw [← h, targetEval_C]; exact SetLike.coe_mem _
  have hw : (D.io e0 : D.A) - D.eA ht c ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; apply hc; rw [← h]; exact SetLike.coe_mem _
  constructor
  · have := D.sourceCharExtendOne_e H ht _ hne
    rwa [map_sub, map_sub, eO_ratFunc_C, targetEval_C] at this
  · rw [Ne, D.targetCharExtendOne_one hw]
    intro h
    apply hc
    have := sub_mem (SetLike.coe_mem (D.io e0)) h
    simpa using this

theorem targetCharExtendOne_const_sub_injective {w : D.A} (hw : w ∉ D.k) {e1 e2 : D.k0}
    (h : D.targetCharExtendOne ((D.io e1 : D.A) - w) = D.targetCharExtendOne ((D.io e2 : D.A) - w)) : e1 = e2 := by
  by_contra hne
  have hp : (D.io e1 : D.A) - w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; apply hw; rw [← h]; exact SetLike.coe_mem _
  have hq : (D.io e2 : D.A) - w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; apply hw; rw [← h]; exact SetLike.coe_mem _
  have hr : D.targetCharExtendOne (((D.io e1 : D.A) - w) / ((D.io e2 : D.A) - w)) = 1 := by
    rw [div_eq_mul_inv, D.targetCharExtendOne_mul hp (inv_ne_zero hq), D.targetCharExtendOne_inv hq, h, mul_inv_cancel]
  rw [D.targetCharExtendOne_one (div_ne_zero hp hq)] at hr
  set ρ := ((D.io e1 : D.A) - w) / ((D.io e2 : D.A) - w) with hρ
  have hρ1 : ρ ≠ 1 := by
    intro h1
    rw [h1, eq_comm, div_eq_one_iff_eq hq, sub_left_inj] at hρ
    exact hne (D.io.injective (Subtype.ext hρ))
  have e : w = (ρ * D.io e2 - D.io e1) / (ρ - 1) := by
    rw [eq_div_iff (sub_ne_zero.mpr hρ1), hρ]
    field_simp
    ring
  apply hw
  rw [e]
  exact div_mem (sub_mem (mul_mem hr (SetLike.coe_mem _)) (SetLike.coe_mem _))
    (sub_mem hr (one_mem _))

end PadicSections.G.FreeP3Datum
