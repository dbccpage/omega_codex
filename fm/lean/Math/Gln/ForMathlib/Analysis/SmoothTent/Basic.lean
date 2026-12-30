import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Gln.ForMathlib.Analysis.SmoothTent.Defs

open Finset

namespace Science.ContourModels.Lines

theorem tent_eq_zero {u : ℝ} (h : 1 ≤ |u|) : tent u = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [tent, Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · rw [tent, Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le h, sub_self]

theorem abs_tent_le (u : ℝ) : |tent u| ≤ 1 := abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (u + 1), Real.smoothTransition.le_one u, tent.eq_1 u],
  by linarith [Real.smoothTransition.le_one (u + 1), Real.smoothTransition.nonneg u, tent.eq_1 u]⟩

theorem contDiff_tent (j : ℕ) : ContDiff ℝ j tent :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub Real.smoothTransition.contDiff

theorem exists_iteratedDeriv_tent_le (m : ℕ) : ∃ c > (0 : ℝ), ∀ j ≤ m, ∀ t, ‖iteratedDeriv j tent t‖ ≤ c := by
  have s : HasCompactSupport tent := .intro (isCompact_closedBall 0 1) fun x hx => tent_eq_zero (by simpa using (not_le.1 (by simpa using hx)).le)
  have k (j : ℕ) : ∃ c, ∀ t, ‖iteratedDeriv j tent t‖ ≤ c := by
    simp only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ((contDiff_tent j).continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support (s.iteratedFDeriv j)
  choose c hc using k
  exact ⟨1 + ∑ j ∈ range (m + 1), |c j|, by positivity, fun j hj t => (hc j t).trans ((le_abs_self _).trans (le_add_of_nonneg_of_le zero_le_one
    (single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) (mem_range_succ_iff.2 hj))))⟩

end Science.ContourModels.Lines
