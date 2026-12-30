import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace PlaceChartPoint

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem aeval_mem_intermediateField₇ (E : IntermediateField K F) {s : F} (hs : s ∈ E) (q : K[X]) : aeval s q ∈ E := by
  induction q using Polynomial.induction_on with
  | C c => simpa using E.algebraMap_mem c
  | add p q hp hq => simpa using E.add_mem hp hq
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact E.mul_mem h hs

theorem rep {f : K[X]} (C : KCurve K F f) {s : F}
    (hx : C.x ∈ IntermediateField.adjoin K ({s} : Set F)) (h : F) :
    ∃ A ∈ IntermediateField.adjoin K ({s} : Set F), ∃ B ∈ IntermediateField.adjoin K ({s} : Set F),
      h = A + B * C.y := by
  set E := IntermediateField.adjoin K ({s} : Set F) with hE
  have hy2 : C.y ^ 2 ∈ E := by rw [C.eq]; exact aeval_mem_intermediateField₇ E hx f
  have hh : h ∈ IntermediateField.adjoin K ({C.x, C.y} : Set F) := by
    rw [C.gen]; exact IntermediateField.mem_top
  induction hh using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨C.x, hx, 0, E.zero_mem, by ring⟩
    · exact ⟨0, E.zero_mem, 1, E.one_mem, by ring⟩
  | algebraMap c => exact ⟨algebraMap K F c, E.algebraMap_mem c, 0, E.zero_mem, by ring⟩
  | add a b _ _ ha hb =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ha
    obtain ⟨A', hA', B', hB', rfl⟩ := hb
    exact ⟨A + A', E.add_mem hA hA', B + B', E.add_mem hB hB', by ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ha
    obtain ⟨A', hA', B', hB', rfl⟩ := hb
    refine ⟨A * A' + B * B' * C.y ^ 2, E.add_mem (E.mul_mem hA hA')
      (E.mul_mem (E.mul_mem hB hB') hy2), A * B' + A' * B,
      E.add_mem (E.mul_mem hA hB') (E.mul_mem hA' hB), by ring⟩
  | inv a _ ha =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ha
    by_cases hyE : C.y ∈ E
    · exact ⟨(A + B * C.y)⁻¹, E.inv_mem (E.add_mem hA (E.mul_mem hB hyE)), 0, E.zero_mem, by ring⟩
    by_cases h0 : A + B * C.y = 0
    · exact ⟨0, E.zero_mem, 0, E.zero_mem, by rw [h0, inv_zero]; ring⟩
    have hN : (A + B * C.y) * (A - B * C.y) ≠ 0 := by
      intro hN
      rcases mul_eq_zero.1 hN with h1 | h1
      · exact h0 h1
      · have hB0 : B ≠ 0 := by
          rintro rfl
          exact h0 (by simpa using h1)
        apply hyE
        have : C.y = A / B := by field_simp; linear_combination -h1
        rw [this]; exact E.div_mem hA hB
    set N := (A + B * C.y) * (A - B * C.y) with hNdef
    have hNE : N = A ^ 2 - B ^ 2 * C.y ^ 2 := by rw [hNdef]; ring
    have hNm : N ∈ E := by
      rw [hNE]; exact E.sub_mem (pow_mem hA 2) (E.mul_mem (pow_mem hB 2) hy2)
    refine ⟨A / N, E.div_mem hA hNm, -B / N, E.div_mem (E.neg_mem hB) hNm, ?_⟩
    have h0' : A - B * C.y ≠ 0 := right_ne_zero_of_mul hN
    rw [hNdef]
    field_simp
    ring

end PlaceChartPoint
end K
end PadicSections

end
