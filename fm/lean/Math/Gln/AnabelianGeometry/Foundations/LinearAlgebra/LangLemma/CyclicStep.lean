import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.Recursion

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

theorem langRecursion_telescoping_sum (p : ℕ) (c : ℕ → k) (α : k) (e : ℕ → V) (n : ℕ) :
    ∑ i ∈ Finset.range n, langRecursion p c α i ^ p • e (i + 1) =
      ∑ i ∈ Finset.range (n + 1), langRecursion p c α i • e i -
        α ^ p • ∑ i ∈ Finset.range (n + 1), c i • e i := by
  induction n with
  | zero => simp [langRecursion, mul_smul, smul_comm (c 0) (α ^ p)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1),
      smul_add]
    have : langRecursion p c α n ^ p = langRecursion p c α (n + 1) - c (n + 1) * α ^ p := by
      simp [langRecursion]
    rw [this, sub_smul, mul_smul, smul_comm (c (n + 1)) (α ^ p)]
    abel

end FunctionFieldLFunctionRoots
end G
end PadicSections
