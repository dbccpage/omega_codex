import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.Freeness.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory.T

private theorem re0 (i : Fin 2) : (a01.1 i).im = 0 := by fin_cases i <;> simp [a01]

theorem freeWord_standard_loop_zero (hV : FrV) (b : PuncturedLine a01) (γ δ : Path b b) (hs : Std b γ δ) :
    fw a01 (discretePathClass γ) = FreeGroup.of 0 := by
  have hc : T.Circ (0 : ℂ) γ := by intro s; rw [(hs.2 s).1, hs.1]; ring
  have h := (hV (Fin 2) a01 0 b γ hc).2.2 re0 (by simp) (by rw [hs.1]; simp)
  have hn : ‖b.1 - 0‖ = 1 / 2 := by rw [hs.1]; norm_num
  rw [hn, crossingWord_of_re_neg _ (by simp) (by norm_num), crossingWord_of_re_mem_unit_interval _ (by simp) (by norm_num) (by norm_num)] at h
  simpa using h

theorem freeWord_standard_loop_eq_of_one (hV : FrV) (b : PuncturedLine a01) (γ δ : Path b b) (hs : Std b γ δ) :
    fw a01 (discretePathClass δ) = FreeGroup.of 1 := by
  have hc : T.Circ (1 : ℂ) δ := by intro s; rw [(hs.2 s).2, hs.1]; ring
  have h := (hV (Fin 2) a01 1 b δ hc).2.2 re0 (by simp) (by rw [hs.1]; simp)
  have hn : ‖b.1 - 1‖ = 1 / 2 := by rw [hs.1]; norm_num
  rw [hn, crossingWord_of_one_lt_re (1 + ((1 / 2 : ℝ) : ℂ)) (by simp) (by norm_num), crossingWord_of_re_mem_unit_interval (1 - ((1 / 2 : ℝ) : ℂ)) (by simp) (by norm_num) (by norm_num)] at h
  simpa using h

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
