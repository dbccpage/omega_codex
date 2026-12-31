import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.MatrixNorm

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G]

theorem ellAdicAlgClosure_norm_eq_one_of_norm_sub_one_lt {u : EllAdicAlgClosure l} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (u - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  · by_contra hlt
    push Not at hlt
    have := IsUltrametricDist.norm_add_le_max (1 - u) u
    rw [sub_add_cancel, norm_one, ← norm_neg, neg_sub] at this
    exact absurd this (not_le.2 (max_lt h hlt))

theorem norm_trace_lt_of_entriesNormLt {r : ℝ} {X : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (h : entriesNormLt r X) :
    ‖Matrix.trace X‖ < r := by
  rw [Matrix.trace_fin_two]; exact ellAdicAlgClosure_norm_add_lt (h 0 0) (h 1 1)

theorem norm_trace_le_one_of_entriesNormLe {X : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (h : entriesNormLe 1 X) :
    ‖Matrix.trace X‖ ≤ 1 := by
  rw [Matrix.trace_fin_two]; exact ellAdicAlgClosure_norm_add_le (h 0 0) (h 1 1)

theorem norm_det_add_one_sub_one_lt_of_entriesNormLt {r : ℝ} (hr : r ≤ 1) {X : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (h : entriesNormLt r X) :
    ‖Matrix.det (X + 1) - 1‖ < r := by
  have e : Matrix.det (X + 1) - 1 = (X 0 0 + X 1 1 + X 0 0 * X 1 1) + -(X 0 1 * X 1 0) := by
    rw [Matrix.det_fin_two]
    simp [Matrix.add_apply]
    ring
  rw [e]
  have hm : ∀ a b : Fin 2, ∀ c d : Fin 2, ‖X a b * X c d‖ < r := by
    intro a b c d
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ((h c d).le.trans hr)) (h a b)
  refine ellAdicAlgClosure_norm_add_lt (ellAdicAlgClosure_norm_add_lt (ellAdicAlgClosure_norm_add_lt (h 0 0) (h 1 1)) (hm 0 0 1 1)) ?_
  rw [norm_neg]; exact hm 0 1 1 0

end FunctionFieldLFunctionRoots
end G
end PadicSections
