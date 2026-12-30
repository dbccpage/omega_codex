import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.AdditiveSubset

namespace PadicSections.G.FreeP3Datum

open Polynomial PadicSections.G.P3L

variable (D : FreeP3Datum)

theorem mul_mem_ratFuncShiftCarrier_of_generic (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {x y : D.Om} (hx : x ∈ D.GG)
    (hy : y ∈ D.GG) : x * y ∈ D.ratFuncShiftCarrier ht ∧ D.carrierMapOfGeneric ht (x * y) = D.g x * D.g y := by
  obtain ⟨yi, gyi⟩ := D.p3_inv H hy
  have hyk : (D.g y)⁻¹ ∉ D.k := by rw [← gyi]; exact D.g_off _ yi
  obtain ⟨d, hd⟩ := D.p3_gen ht [(D.g x, 0, 1), ((D.g y)⁻¹, D.g x, -1), ((D.g y)⁻¹, 0, 1)] (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨D.g_off _ hx, by simp⟩
      · exact ⟨hyk, by simp⟩
      · exact ⟨hyk, by simp⟩)
  have i1 := hd _ (List.mem_cons_self ..)
  have i2 := hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have i3 := hd _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [OneMemClass.coe_one, one_mul, zero_add] at i1 i2 i3
  obtain ⟨x1, gx1⟩ := D.sub_eval_mem_generic H ht hx d i1
  have i2' : LinearIndependentTriple D.k 1 (D.g (x - D.eO ht d)) (D.g y⁻¹) := by
    rw [gx1, gyi]; apply linearIndependentTriple_swap; convert i2 using 1; push_cast; ring
  obtain ⟨-, -, z1, gz1⟩ := D.p3_sh H x1 yi i2'
  obtain ⟨e1, ge1⟩ := D.eval_mem_generic_of_targetEval_notMem H ht d (notMem_right_of_linearIndependentTriple D.k i3)
  have i3' : LinearIndependentTriple D.k 1 (D.g (D.eO ht d)) (D.g y⁻¹) := by
    rw [ge1, gyi]; exact linearIndependentTriple_swap D.k i3
  obtain ⟨-, -, z2, gz2⟩ := D.p3_sh H e1 yi i3'
  have ex : x * y = (x - D.eO ht d) / y⁻¹ + D.eO ht d / y⁻¹ := by
    rw [div_inv_eq_mul, div_inv_eq_mul]; ring
  obtain ⟨a1, b1⟩ := D.mem_ratFuncShiftCarrier_of_generic H ht z1
  obtain ⟨a2, b2⟩ := D.mem_ratFuncShiftCarrier_of_generic H ht z2
  obtain ⟨a, b⟩ := D.p3_add H ht a1 a2
  rw [← ex] at a b
  refine ⟨a, ?_⟩
  rw [b, b1, b2, gz1, gz2, gx1, ge1, gyi, div_inv_eq_mul, div_inv_eq_mul]
  ring

theorem mul_eval_mem_ratFuncShiftCarrier (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {x : D.Om} (hx : x ∈ D.GG)
    (c : RatFunc D.k0) : x * D.eO ht c ∈ D.ratFuncShiftCarrier ht ∧ D.carrierMapOfGeneric ht (x * D.eO ht c) = D.g x * D.eA ht c := by
  by_cases hc : ∃ l : D.k0, c = RatFunc.C l
  · obtain ⟨l, rfl⟩ := hc
    simp only [eO_ratFunc_C, targetEval_C]
    by_cases hl : l = 0
    · subst hl
      have := D.eval_mem_ratFuncShiftCarrier H ht 0
      simp only [map_zero] at this
      simpa using this
    · obtain ⟨a1, b1⟩ := D.p3_smul H hx l hl
      obtain ⟨a, b⟩ := D.mem_ratFuncShiftCarrier_of_generic H ht a1
      rw [mul_comm] at a b
      refine ⟨a, ?_⟩
      rw [b, mul_comm, b1, mul_comm]
  · push Not at hc
    obtain ⟨e1, ge1⟩ := H.ratFunc_apply_mem_and_compatible t ht c hc
    obtain ⟨a, b⟩ := D.mul_mem_ratFuncShiftCarrier_of_generic H ht hx e1
    exact ⟨a, by rw [eO_eq_ratFuncEvalAt, b, ge1]; rfl⟩

theorem p3_mul (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {r s : D.Om} (hr : r ∈ D.ratFuncShiftCarrier ht)
    (hs : s ∈ D.ratFuncShiftCarrier ht) :
    r * s ∈ D.ratFuncShiftCarrier ht ∧ D.carrierMapOfGeneric ht (r * s) = D.carrierMapOfGeneric ht r * D.carrierMapOfGeneric ht s := by
  obtain ⟨h, ex⟩ := hr
  obtain ⟨h', ey⟩ := hs
  rw [(D.p3_spec H ht ex).2, (D.p3_spec H ht ey).2]
  obtain ⟨a1, b1⟩ := D.mul_mem_ratFuncShiftCarrier_of_generic H ht ex ey
  obtain ⟨a2, b2⟩ := D.mul_eval_mem_ratFuncShiftCarrier H ht ex h'
  obtain ⟨a3, b3⟩ := D.mul_eval_mem_ratFuncShiftCarrier H ht ey h
  obtain ⟨a4, b4⟩ := D.eval_mem_ratFuncShiftCarrier H ht (h * h')
  obtain ⟨n2, m2⟩ := D.neg_mem_ratFuncShiftCarrier H ht a2
  obtain ⟨n3, m3⟩ := D.neg_mem_ratFuncShiftCarrier H ht a3
  obtain ⟨s1, t1⟩ := D.p3_add H ht a1 n2
  obtain ⟨s2, t2⟩ := D.p3_add H ht s1 n3
  obtain ⟨s3, t3⟩ := D.p3_add H ht s2 a4
  have e : (r + D.eO ht h) * (s + D.eO ht h') + -((r + D.eO ht h) * D.eO ht h')
      + -((s + D.eO ht h') * D.eO ht h) + D.eO ht (h * h') = r * s := by
    rw [map_mul]; ring
  rw [e] at s3 t3
  refine ⟨s3, ?_⟩
  rw [t3, t2, t1, b1, m2, m3, b2, b3, b4, map_mul]
  ring

def ratFuncShiftSubring (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) : Subring D.Om where
  carrier := D.ratFuncShiftCarrier ht
  zero_mem' := by simpa using (D.eval_mem_ratFuncShiftCarrier H ht 0).1
  one_mem' := by simpa using (D.eval_mem_ratFuncShiftCarrier H ht 1).1
  add_mem' ha hb := (D.p3_add H ht ha hb).1
  mul_mem' ha hb := (D.p3_mul H ht ha hb).1
  neg_mem' ha := (D.neg_mem_ratFuncShiftCarrier H ht ha).1

noncomputable def subringRingHomOfGeneric (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) : D.ratFuncShiftSubring H ht →+* D.A where
  toFun x := D.carrierMapOfGeneric ht x.1
  map_one' := by simpa using (D.eval_mem_ratFuncShiftCarrier H ht 1).2
  map_zero' := by simpa using (D.eval_mem_ratFuncShiftCarrier H ht 0).2
  map_add' a b := (D.p3_add H ht a.2 b.2).2
  map_mul' a b := (D.p3_mul H ht a.2 b.2).2

theorem subringRingHomOfGeneric_apply (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) (x : D.ratFuncShiftSubring H ht) :
    D.subringRingHomOfGeneric H ht x = D.carrierMapOfGeneric ht x.1 := rfl

end PadicSections.G.FreeP3Datum
