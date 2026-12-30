import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.Constants

namespace PadicSections.G.FreeP3Datum

open Polynomial PadicSections.G.P3L

variable (D : FreeP3Datum)

theorem p3_val (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) (u : D.Om) :
    u ∈ D.ratFuncShiftCarrier ht ∨ u⁻¹ ∈ D.ratFuncShiftCarrier ht := by
  by_contra hn
  push Not at hn
  obtain ⟨hu, hui⟩ := hn
  have hu0 : u ≠ 0 := by
    rintro rfl; apply hu; simpa using (D.eval_mem_ratFuncShiftCarrier H ht 0).1
  have hf := D.g_off t ht
  have hf2 : D.g t ^ 2 ∉ D.k := by
    intro h
    apply D.aeval_ne_zero_of_notMem_constants hf (X ^ 2 - C ⟨_, h⟩) (X_pow_sub_C_ne_zero two_pos _)
    simp only [map_sub, aeval_X_pow, aeval_C]
    change D.g t ^ 2 - D.g t ^ 2 = 0
    exact sub_self _
  have eX : D.eA ht RatFunc.X = D.g t := targetEval_X _ _
  have eX2 : D.eA ht (RatFunc.X ^ 2) = D.g t ^ 2 := by rw [map_pow, targetEval_X]
  have h1 : D.eA ht RatFunc.X ∉ D.k := by rw [eX]; exact hf
  have h2 : D.eA ht (RatFunc.X ^ 2) ∉ D.k := by rw [eX2]; exact hf2
  have h1i : D.eA ht (RatFunc.X)⁻¹ ∉ D.k := by
    rw [map_inv₀]; exact fun h => h1 (by simpa using inv_mem h)
  have h2i : D.eA ht (RatFunc.X ^ 2)⁻¹ ∉ D.k := by
    rw [map_inv₀]; exact fun h => h2 (by simpa using inv_mem h)
  have K1 := D.p3_const H ht hu h1i h2i
  have K2 := D.p3_const H ht hui h1 h2
  have hX0 : (RatFunc.X : RatFunc D.k0) ≠ 0 := RatFunc.X_ne_zero
  have I1 := D.p3_ident H ht hu0 hu hX0
  have I2 := D.p3_ident H ht hu0 hu (pow_ne_zero 2 hX0)
  rw [K2, I2, K1] at I1
  have e1 := mul_right_cancel (mul_right_cancel I1)
  have ht0 := D.p3_ne0 ht
  rw [map_pow, eO_ratFunc_X, pow_two, D.sourceCharExtendOne_mul ht0 ht0] at e1
  have e2 : D.sourceCharExtendOne t = 1 := mul_eq_left.mp e1
  have e3 := D.sourceCharExtendOne_e H ht RatFunc.X hX0
  rw [eO_ratFunc_X, targetEval_X, e2, eq_comm, D.targetCharExtendOne_one (fun h => hf (by rw [h]; exact zero_mem _))] at e3
  exact hf e3

def valuationSubringOfGeneric (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) : ValuationSubring D.Om :=
  { D.ratFuncShiftSubring H ht with mem_or_inv_mem' := fun x => D.p3_val H ht x }

theorem mem_valuationSubringOfGeneric_iff (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {x : D.Om} :
    x ∈ D.valuationSubringOfGeneric H ht ↔ x ∈ D.ratFuncShiftCarrier ht := Iff.rfl

noncomputable def valuationSubringRingHom (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) : D.valuationSubringOfGeneric H ht →+* D.A where
  toFun x := D.carrierMapOfGeneric ht x.1
  map_one' := by simpa using (D.eval_mem_ratFuncShiftCarrier H ht 1).2
  map_zero' := by simpa using (D.eval_mem_ratFuncShiftCarrier H ht 0).2
  map_add' a b := (D.p3_add H ht a.2 b.2).2
  map_mul' a b := (D.p3_mul H ht a.2 b.2).2

theorem p3_diff (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {x : D.Om} (hx : x ∈ D.ratFuncShiftCarrier ht) :
    ∃ y ∈ D.GG, ∃ y' ∈ D.GG, x = y - y' := by
  obtain ⟨h, ex⟩ := hx
  obtain ⟨d, hd⟩ := D.p3_gen ht [(D.g (x + D.eO ht h), D.eA ht h, -1), (D.g t, 0, 1)] (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨D.g_off _ ex, by simp⟩
      · exact ⟨D.g_off _ ht, by simp⟩)
  have i1 := hd _ (List.mem_cons_self ..)
  have i2 := hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [OneMemClass.coe_one, one_mul, zero_add] at i1 i2
  have c1 : D.eA ht h + ((-1 : D.k) : D.A) * D.eA ht d = D.eA ht (h - d) := by
    rw [map_sub]; push_cast; ring
  rw [c1] at i1
  obtain ⟨y1, -⟩ := D.sub_eval_mem_generic H ht ex _ i1
  obtain ⟨y2, -⟩ := D.eval_mem_generic_of_targetEval_notMem H ht d (notMem_right_of_linearIndependentTriple D.k i2)
  refine ⟨_, y1, _, y2, ?_⟩
  rw [map_sub]; ring

end PadicSections.G.FreeP3Datum

namespace PadicSections.G

theorem freeP3_holds : FreeP3 := by
  intro D H
  obtain ⟨t, ht⟩ := D.ElementSetNonempty
  refine ⟨D.valuationSubringOfGeneric H ht, D.valuationSubringRingHom H ht, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx0, hxi⟩ := D.inv_mem_ratFuncShiftCarrier H ht x.2 hx
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hxi⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · intro x
    exact D.p3_diff H ht x.2
  · intro u hu
    obtain ⟨a, b⟩ := D.mem_ratFuncShiftCarrier_of_generic H ht hu
    exact ⟨a, b⟩
  · intro c
    obtain ⟨a, b⟩ := D.eval_mem_ratFuncShiftCarrier H ht (RatFunc.C c)
    rw [FreeP3Datum.eO_ratFunc_C] at a b
    rw [FreeP3Datum.targetEval_C] at b
    exact ⟨a, b⟩

end PadicSections.G
