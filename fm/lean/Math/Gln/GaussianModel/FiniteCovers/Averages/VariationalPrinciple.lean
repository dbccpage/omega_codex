import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives
open scoped ENNReal

variable {L : Lin} [World L] {g g' : L.SubspaceFlag → ℝ} {Y Y' y : L.SubspaceFlag} {ε : ℝ}

structure IsAverage (g : L.SubspaceFlag → ℝ) (Y : L.SubspaceFlag) : Prop where
  finite : Y.height ≠ ∞
  le {y : L.SubspaceFlag} : y.height ≠ ∞ → g y ≤ pair Y y
  eq : g Y = ‖Y‖ ^ 2

namespace IsAverage
variable (h : IsAverage g Y) (h' : IsAverage g' Y')
include h

theorem net_le (f : y.height ≠ ∞) : 2 * g y - ‖y‖ ^ 2 ≤ ‖Y‖ ^ 2 - d2 Y y ^ 2 := by linarith [h.le f, d2_sq Y y]

theorem norm_le (p : 0 ≤ ε) (l : g Y ≤ ε * ‖Y‖) : ‖Y‖ ≤ ε := by nlinarith [h.eq]

include h'

theorem le_rise : d2 Y Y' ^ 2 + 2 * (g' Y - g Y) ≤ ‖Y'‖ ^ 2 - ‖Y‖ ^ 2 := by rw [d2_comm]; linarith [h'.net_le h.finite, h.eq]

theorem d2_sq_le : d2 Y Y' ^ 2 ≤ g Y - g' Y - g Y' + g' Y' := by
  have := h'.le_rise h; rw [d2_comm] at this; linarith [h.le_rise h']

theorem d2_le (p : 0 ≤ ε) (l : g Y - g' Y - g Y' + g' Y' ≤ ε * d2 Y Y') : d2 Y Y' ≤ ε := by nlinarith [h.d2_sq_le h']

theorem rise_le (l : g Y - g' Y - g Y' + g' Y' ≤ ε * d2 Y Y') : ‖Y'‖ ^ 2 - ‖Y‖ ^ 2 ≤ 2 * (g' Y - g Y) + ε ^ 2 := by
  have := h'.le_rise h; rw [d2_comm] at this; linarith [sq_nonneg (ε - d2 Y Y')]

theorem unique (e : ∀ y : L.SubspaceFlag, y.height ≠ ∞ → g y = g' y) : Y = Y' :=
  d2_eq_zero.1 (le_antisymm (h.d2_le h' le_rfl (by simp [e _ h.finite, e _ h'.finite])) (d2_nonneg ..))

end IsAverage
end FiniteCoverTheory
