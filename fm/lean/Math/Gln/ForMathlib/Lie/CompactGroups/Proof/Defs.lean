import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Matrix

namespace Science.CompactGroups

def traceInner {n : Type*} [Fintype n] : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun X Y => (Xᵀ * Y).trace) (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)

end Science.CompactGroups
