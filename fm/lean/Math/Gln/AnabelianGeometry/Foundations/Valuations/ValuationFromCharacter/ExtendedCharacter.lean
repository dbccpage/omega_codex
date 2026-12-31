import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.Subring

namespace PadicSections.G.FreeP3Datum

open Polynomial PadicSections.G.P3L

variable (D : FreeP3Datum)

theorem p3_inv1 (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {r : D.Om} (hr : r ∈ D.ratFuncShiftCarrier ht)
    (hk : D.carrierMapOfGeneric ht r ∉ D.k) : r ∈ D.GG ∧ D.g r = D.carrierMapOfGeneric ht r := by
  obtain ⟨h, ex⟩ := hr
  have hp := (D.p3_spec H ht ex).2
  obtain ⟨d, hd⟩ := D.p3_gen ht [(D.g (r + D.eO ht h), D.eA ht h, -1), (D.carrierMapOfGeneric ht r, 0, 1)] (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨D.g_off _ ex, by simp⟩
      · exact ⟨hk, by simp⟩)
  have i1 := hd _ (List.mem_cons_self ..)
  have i2 := hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [OneMemClass.coe_one, one_mul, zero_add] at i1 i2
  have c1 : D.eA ht h + ((-1 : D.k) : D.A) * D.eA ht d = D.eA ht (h - d) := by
    rw [map_sub]; push_cast; ring
  rw [c1] at i1
  obtain ⟨y1, gy1⟩ := D.sub_eval_mem_generic H ht ex _ i1
  have i2' : LinearIndependentTriple D.k 1 (D.g (r + D.eO ht h - D.eO ht (h - d))) (D.eA ht d) := by
    rw [gy1]; convert linearIndependentTriple_add_left D.k i2 using 2; rw [hp, map_sub]; ring
  obtain ⟨y2, gy2⟩ := D.sub_eval_mem_generic H ht y1 _ i2'
  have e : r + D.eO ht h - D.eO ht (h - d) - D.eO ht d = r := by rw [map_sub]; ring
  rw [e] at y2 gy2
  refine ⟨y2, ?_⟩
  rw [gy2, gy1, hp, map_sub]; ring

theorem inv_mem_ratFuncShiftCarrier (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {r : D.Om} (hr : r ∈ D.ratFuncShiftCarrier ht)
    (h0 : D.carrierMapOfGeneric ht r ≠ 0) : r ≠ 0 ∧ r⁻¹ ∈ D.ratFuncShiftCarrier ht := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply h0
    simpa using (D.eval_mem_ratFuncShiftCarrier H ht 0).2
  refine ⟨hr0, ?_⟩
  by_cases hk : D.carrierMapOfGeneric ht r ∈ D.k
  · obtain ⟨a1, b1⟩ := D.p3_mul H ht (D.mem_ratFuncShiftCarrier_of_generic H ht ht).1 hr
    have hk2 : D.carrierMapOfGeneric ht (t * r) ∉ D.k := by
      rw [b1, (D.mem_ratFuncShiftCarrier_of_generic H ht ht).2]
      intro hm
      apply D.g_off t ht
      have := mul_mem hm (inv_mem hk)
      rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one] at this
    obtain ⟨g1, -⟩ := D.p3_inv1 H ht a1 hk2
    obtain ⟨g2, -⟩ := D.p3_inv H g1
    have := (D.p3_mul H ht (D.mem_ratFuncShiftCarrier_of_generic H ht ht).1 (D.mem_ratFuncShiftCarrier_of_generic H ht g2).1).1
    have ht0 := D.p3_ne0 ht
    convert this using 1
    field_simp
  · obtain ⟨g1, -⟩ := D.p3_inv1 H ht hr hk
    exact (D.mem_ratFuncShiftCarrier_of_generic H ht (D.p3_inv H g1).1).1

theorem p3_unit (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) (x : D.ratFuncShiftSubring H ht)
    (h0 : D.subringRingHomOfGeneric H ht x ≠ 0) : IsUnit x := by
  obtain ⟨hx0, hxi⟩ := D.inv_mem_ratFuncShiftCarrier H ht x.2 h0
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, hxi⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

noncomputable def sourceCharExtendOne (x : D.Om) : Multiplicative D.DD := by
  classical
  exact if hx : x = 0 then 1 else D.ka (Units.mk0 x hx)

noncomputable def targetCharExtendOne (x : D.A) : Multiplicative D.DD := by
  classical
  exact if hx : x = 0 then 1 else D.br (Units.mk0 x hx)

theorem sourceCharExtendOne_mk {x : D.Om} (hx : x ≠ 0) : D.sourceCharExtendOne x = D.ka (Units.mk0 x hx) := by
  unfold sourceCharExtendOne; rw [dif_neg hx]

theorem targetCharExtendOne_mk {x : D.A} (hx : x ≠ 0) : D.targetCharExtendOne x = D.br (Units.mk0 x hx) := by
  unfold targetCharExtendOne; rw [dif_neg hx]

theorem sourceCharExtendOne_mul {x y : D.Om} (hx : x ≠ 0) (hy : y ≠ 0) : D.sourceCharExtendOne (x * y) = D.sourceCharExtendOne x * D.sourceCharExtendOne y := by
  rw [D.sourceCharExtendOne_mk hx, D.sourceCharExtendOne_mk hy, D.sourceCharExtendOne_mk (mul_ne_zero hx hy), ← map_mul]
  congr 1
  exact Units.ext rfl

theorem sourceCharExtendOne_inv {x : D.Om} (hx : x ≠ 0) : D.sourceCharExtendOne x⁻¹ = (D.sourceCharExtendOne x)⁻¹ := by
  rw [D.sourceCharExtendOne_mk hx, D.sourceCharExtendOne_mk (inv_ne_zero hx), ← map_inv]
  congr 1; ext; simp

theorem sourceCharExtendOne_div {x y : D.Om} (hx : x ≠ 0) (hy : y ≠ 0) : D.sourceCharExtendOne (x / y) = D.sourceCharExtendOne x / D.sourceCharExtendOne y := by
  rw [div_eq_mul_inv, D.sourceCharExtendOne_mul hx (inv_ne_zero hy), D.sourceCharExtendOne_inv hy, div_eq_mul_inv]

theorem targetCharExtendOne_mul {x y : D.A} (hx : x ≠ 0) (hy : y ≠ 0) : D.targetCharExtendOne (x * y) = D.targetCharExtendOne x * D.targetCharExtendOne y := by
  rw [D.targetCharExtendOne_mk hx, D.targetCharExtendOne_mk hy, D.targetCharExtendOne_mk (mul_ne_zero hx hy), ← map_mul]
  congr 1
  exact Units.ext rfl

theorem targetCharExtendOne_inv {x : D.A} (hx : x ≠ 0) : D.targetCharExtendOne x⁻¹ = (D.targetCharExtendOne x)⁻¹ := by
  rw [D.targetCharExtendOne_mk hx, D.targetCharExtendOne_mk (inv_ne_zero hx), ← map_inv]
  congr 1; ext; simp

theorem targetCharExtendOne_one {x : D.A} (hx : x ≠ 0) : D.targetCharExtendOne x = 1 ↔ x ∈ D.k := by
  rw [D.targetCharExtendOne_mk hx]; exact D.kernelCondition _

theorem sourceCharExtendOne_e (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) (c : RatFunc D.k0) (hc : c ≠ 0) :
    D.sourceCharExtendOne (D.eO ht c) = D.targetCharExtendOne (D.eA ht c) := by
  have h1 : D.eO ht c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have h2 : D.eA ht c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [D.sourceCharExtendOne_mk h1, D.targetCharExtendOne_mk h2]
  exact H.class_ratFunc_apply_eq t ht c _ _ rfl rfl

theorem sourceCharExtendOne_k0 (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) (c : D.k0) : D.sourceCharExtendOne (c : D.Om) = 1 := by
  by_cases hc : c = 0
  · subst hc; simp [sourceCharExtendOne]
  · have := D.sourceCharExtendOne_e H ht (RatFunc.C c) (by simpa using hc)
    rw [eO_ratFunc_C, targetEval_C] at this
    rw [this, D.targetCharExtendOne_one (by simpa using hc)]
    exact SetLike.coe_mem _

theorem p3_p0 (H : D.Hyp) {z : D.Om} (hz : z ∉ D.GG) (h0 : z ≠ 0) (h1 : z - 1 ≠ 0)
    (hk : D.sourceCharExtendOne z ≠ 1) : D.sourceCharExtendOne (z - 1) = 1 ∨ D.sourceCharExtendOne (z - 1) = D.sourceCharExtendOne z := by
  rw [D.sourceCharExtendOne_mk h0] at hk ⊢
  rw [D.sourceCharExtendOne_mk h1]
  exact H.p0 _ _ hz hk rfl

end PadicSections.G.FreeP3Datum
