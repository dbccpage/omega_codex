import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TranscendenceDegreeOne₂

open AlgebraicIndependent

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem indep_one (z : L) (hz : Transcendental k z) : (matroid k L).Indep {z} := by
  rw [matroid_indep_iff]
  unfold AlgebraicIndepOn
  rw [algebraicIndependent_unique_type_iff]
  simpa using hz

theorem adjoin_sub (x : L) :
    (IntermediateField.adjoin k {x} : Set L) ⊆ (matroid k L).closure {x} := by
  intro y hy
  have hy' : y ∈ Subfield.closure (Set.range (algebraMap k L) ∪ {x}) := hy
  clear hy
  rw [matroid_closure_eq]
  induction hy' using Subfield.closure_induction with
  | mem z hz =>
    rcases hz with ⟨c, rfl⟩ | hz
    · exact Subalgebra.algebraMap_mem _ (algebraMap k (Algebra.adjoin k ({x} : Set L)) c)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact (isAlgebraic_algebraMap
        (⟨z, Algebra.subset_adjoin (Set.mem_singleton z)⟩ : Algebra.adjoin k ({z} : Set L)))
  | one => exact one_mem _
  | add a b _ _ h1 h2 => exact add_mem h1 h2
  | neg a _ h => exact neg_mem h
  | inv a _ h => exact IsAlgebraic.inv (K := L) h
  | mul a b _ _ h1 h2 => exact mul_mem h1 h2

theorem alg_of_fun (x t : L) (hx : Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) L)
    (ht : Transcendental k t) (z : L) : IsAlgebraic (Algebra.adjoin k ({t} : Set L)) z := by
  let M := matroid k L
  have hall : ∀ w : L, w ∈ M.closure {x} := by
    intro w
    apply M.closure_subset_closure_of_subset_closure (adjoin_sub x)
    rw [matroid_closure_eq]
    obtain ⟨P, hP0, hPw⟩ := hx.isAlgebraic w
    let C : Set L := (IntermediateField.adjoin k {x} : Set L)
    let Q : Polynomial (Algebra.adjoin k C) :=
      P.map (Subalgebra.inclusion (show (IntermediateField.adjoin k {x}).toSubalgebra ≤
        Algebra.adjoin k C from Algebra.subset_adjoin)).toRingHom
    refine ⟨Q, ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (Subalgebra.inclusion_injective _)).2 hP0
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hPw
  have htn : t ∉ M.closure ∅ := by
    have := (indep_one t ht).notMem_closure_sdiff_of_mem (Set.mem_singleton t)
    simpa using this
  have hxt : x ∈ M.closure {t} := by
    have := M.mem_closure_insert (X := ∅) (f := x) htn (by simpa using hall t)
    simpa using this
  have hsub : M.closure {x} ⊆ M.closure {t} :=
    M.closure_subset_closure_of_subset_closure (by simpa using hxt)
  have hz := hsub (hall z)
  rw [matroid_closure_eq] at hz
  exact hz

end TranscendenceDegreeOne₂
end G
end PadicSections
