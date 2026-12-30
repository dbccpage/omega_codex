import Mathlib

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

theorem denseRange_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (ι : K →+* ℂ_[p]) : DenseRange ι := by
  have closed := ι.fieldRange.isClosed_topologicalClosure
  have padic_mem (a : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] a ∈ ι.fieldRange.topologicalClosure :=
    (Padic.denseRange_ratCast p).induction_on a (closed.preimage (continuous_algebraMap _ _))
      fun q ↦ by simp
  let C : IntermediateField ℚ_[p] ℂ_[p] := Subfield.toIntermediateField _ padic_mem
  let : Algebra K C := (ι.codRestrict C fun x ↦ subset_closure ⟨x, rfl⟩).toAlgebra
  have dense : DenseRange (algebraMap K C) := by
    rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
    rfl
  have : CompleteSpace C := closed.completeSpace_coe
  have : IsAlgClosed C := .of_denseRange dense
  have algebraic_mem (a : PadicAlgCl p) : (a : ℂ_[p]) ∈ C := by
    have integral : IsIntegral ℚ_[p] (a : ℂ_[p]) := (Algebra.IsIntegral.isIntegral a).algebraMap
    exact integral.mem_intermediateField_of_minpoly_splits (IsAlgClosed.splits _)
  exact fun z ↦ UniformSpace.Completion.denseRange_coe.induction_on z closed algebraic_mem

end PadicComplex
