import Mathlib

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem trace_algebraMap_const_eq_algebraMap_trace {ka K ka' K' : Type} [Field ka] [Field K] [Algebra ka K] [Field ka']
    [Field K'] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K']
    (hc : ∀ a, algebraMap K K' (algebraMap ka K a) = algebraMap ka' K' (algebraMap ka ka' a))
    {n : ℕ} (α : Module.Basis (Fin n) ka ka') (w : Module.Basis (Fin n) K K')
    (hw : ∀ j, w j = algebraMap ka' K' (α j)) (z : ka') :
    Algebra.trace K K' (algebraMap ka' K' z) = algebraMap ka K (Algebra.trace ka ka' z) := by
  rw [Algebra.trace_eq_matrix_trace w, Algebra.trace_eq_matrix_trace α, Matrix.trace, Matrix.trace,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have h1 : algebraMap ka' K' z * w i = ∑ k, algebraMap ka K (α.repr (z * α i) k) • w k := by
    rw [hw i, ← map_mul]
    conv_lhs => rw [← α.sum_repr (z * α i)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hw k, Algebra.smul_def (α.repr (z * α i) k), map_mul, ← hc, Algebra.smul_def]
  rw [h1, w.repr_sum_self]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
