import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.RationalFunctionShift

namespace PadicSections.G.FreeP3Datum

open Polynomial PadicSections.G.P3L

variable (D : FreeP3Datum)

def ratFuncShiftCarrier {t : D.Om} (ht : t ∈ D.GG) : Set D.Om := {r | ∃ h : RatFunc D.k0, r + D.eO ht h ∈ D.GG}

noncomputable def carrierMapOfGeneric {t : D.Om} (ht : t ∈ D.GG) (r : D.Om) : D.A := by
  classical
  exact if hr : r ∈ D.ratFuncShiftCarrier ht then D.g (r + D.eO ht hr.choose) - D.eA ht hr.choose else 0

theorem p3_wd (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {r : D.Om} {h1 h2 : RatFunc D.k0}
    (e1 : r + D.eO ht h1 ∈ D.GG) (e2 : r + D.eO ht h2 ∈ D.GG) :
    D.g (r + D.eO ht h1) - D.eA ht h1 = D.g (r + D.eO ht h2) - D.eA ht h2 := by
  obtain ⟨d, hd⟩ := D.p3_gen ht [(D.g (r + D.eO ht h1), D.eA ht h1, -1),
    (D.g (r + D.eO ht h2), D.eA ht h2, -1)] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨D.g_off _ e1, by simp⟩
      · exact ⟨D.g_off _ e2, by simp⟩)
  have i1 := hd _ (List.mem_cons_self ..)
  have i2 := hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only at i1 i2
  have c1 : D.eA ht h1 + ((-1 : D.k) : D.A) * D.eA ht d = D.eA ht (h1 - d) := by
    rw [map_sub]; push_cast; ring
  have c2 : D.eA ht h2 + ((-1 : D.k) : D.A) * D.eA ht d = D.eA ht (h2 - d) := by
    rw [map_sub]; push_cast; ring
  rw [c1] at i1
  rw [c2] at i2
  obtain ⟨-, q1⟩ := D.sub_eval_mem_generic H ht e1 _ i1
  obtain ⟨-, q2⟩ := D.sub_eval_mem_generic H ht e2 _ i2
  have r1 : r + D.eO ht h1 - D.eO ht (h1 - d) = r + D.eO ht d := by rw [map_sub]; ring
  have r2 : r + D.eO ht h2 - D.eO ht (h2 - d) = r + D.eO ht d := by rw [map_sub]; ring
  rw [r1, map_sub] at q1
  rw [r2, map_sub] at q2
  linear_combination q2 - q1

theorem p3_spec (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {r : D.Om} {h : RatFunc D.k0}
    (e : r + D.eO ht h ∈ D.GG) :
    r ∈ D.ratFuncShiftCarrier ht ∧ D.carrierMapOfGeneric ht r = D.g (r + D.eO ht h) - D.eA ht h := by
  have hr : r ∈ D.ratFuncShiftCarrier ht := ⟨h, e⟩
  refine ⟨hr, ?_⟩
  unfold carrierMapOfGeneric
  rw [dif_pos hr]
  exact D.p3_wd H ht hr.choose_spec e

theorem mem_ratFuncShiftCarrier_of_generic (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {x : D.Om} (hx : x ∈ D.GG) :
    x ∈ D.ratFuncShiftCarrier ht ∧ D.carrierMapOfGeneric ht x = D.g x := by
  have e : x + D.eO ht 0 ∈ D.GG := by simpa using hx
  obtain ⟨a, b⟩ := D.p3_spec H ht e
  refine ⟨a, ?_⟩
  rw [b]; simp

theorem eval_mem_ratFuncShiftCarrier (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) (c : RatFunc D.k0) :
    D.eO ht c ∈ D.ratFuncShiftCarrier ht ∧ D.carrierMapOfGeneric ht (D.eO ht c) = D.eA ht c := by
  have e : D.eO ht c + D.eO ht (RatFunc.X - c) ∈ D.GG := by
    rw [map_sub, eO_ratFunc_X]; simpa using ht
  obtain ⟨a, b⟩ := D.p3_spec H ht e
  refine ⟨a, ?_⟩
  rw [b, map_sub, map_sub, eO_ratFunc_X, targetEval_X]
  simp

theorem p3_add (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {r s : D.Om} (hr : r ∈ D.ratFuncShiftCarrier ht)
    (hs : s ∈ D.ratFuncShiftCarrier ht) :
    r + s ∈ D.ratFuncShiftCarrier ht ∧ D.carrierMapOfGeneric ht (r + s) = D.carrierMapOfGeneric ht r + D.carrierMapOfGeneric ht s := by
  obtain ⟨h, ex⟩ := hr
  obtain ⟨h', ey⟩ := hs
  rw [(D.p3_spec H ht ex).2, (D.p3_spec H ht ey).2]
  obtain ⟨d, hd⟩ := D.p3_gen ht [(D.g (s + D.eO ht h'), 0, 1),
    (D.g (r + D.eO ht h), -D.g (s + D.eO ht h'), 1)] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨D.g_off _ ey, by simp⟩
      · exact ⟨D.g_off _ ex, by simp⟩)
  have i1 := hd _ (List.mem_cons_self ..)
  have i2 := hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [OneMemClass.coe_one, one_mul, zero_add] at i1 i2
  obtain ⟨y1, gy1⟩ := D.sub_eval_mem_generic H ht ey d i1
  obtain ⟨y2, gy2⟩ := D.p3_neg H y1
  have i2' : LinearIndependentTriple D.k 1 (D.g (r + D.eO ht h)) (D.g (-(s + D.eO ht h' - D.eO ht d))) := by
    rw [gy2, gy1]; convert i2 using 1; ring
  obtain ⟨z1, gz1, -, -⟩ := D.p3_sh H ex y2 i2'
  have ez : r + s + D.eO ht (h + h' - d) = r + D.eO ht h - -(s + D.eO ht h' - D.eO ht d) := by
    rw [map_sub, map_add]; ring
  rw [← ez] at z1 gz1
  obtain ⟨a, b⟩ := D.p3_spec H ht z1
  refine ⟨a, ?_⟩
  rw [b, gz1, gy2, gy1, map_sub, map_add]
  ring

theorem neg_mem_ratFuncShiftCarrier (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {r : D.Om} (hr : r ∈ D.ratFuncShiftCarrier ht) :
    -r ∈ D.ratFuncShiftCarrier ht ∧ D.carrierMapOfGeneric ht (-r) = -D.carrierMapOfGeneric ht r := by
  obtain ⟨h, ex⟩ := hr
  rw [(D.p3_spec H ht ex).2]
  obtain ⟨y1, gy1⟩ := D.p3_neg H ex
  have e : -r + D.eO ht (-h) = -(r + D.eO ht h) := by rw [map_neg]; ring
  rw [← e] at y1 gy1
  obtain ⟨a, b⟩ := D.p3_spec H ht y1
  refine ⟨a, ?_⟩
  rw [b, gy1, map_neg]
  ring

end PadicSections.G.FreeP3Datum
