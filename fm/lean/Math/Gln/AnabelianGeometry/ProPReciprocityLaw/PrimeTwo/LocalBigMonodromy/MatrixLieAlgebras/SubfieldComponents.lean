import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two

theorem mem_of_components_mem (F : Type) {E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (W : Submodule E (ι → E)) (c : ι → E) (h : ∀ l : E →ₗ[F] F, (fun i => algebraMap F E (l (c i))) ∈ W) : c ∈ W := by
  classical
  let b := Module.Free.chooseBasis F E
  let s := Finset.univ.biUnion fun i => (b.repr (c i)).support
  convert W.sum_mem (t := s) fun k _ => W.smul_mem (b k) (h (b.coord k))
  ext i
  refine (b.linearCombination_repr (c i)).symm.trans ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := s) _
    (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hk⟩) _ (by simp)]
  simp [Algebra.smul_def, mul_comm]

end MainClauses.AnabelianReciprocity.ProP.Two
