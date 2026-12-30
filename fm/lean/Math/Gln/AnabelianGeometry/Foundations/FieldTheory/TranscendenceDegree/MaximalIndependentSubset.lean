import Gln.AnabelianGeometry.Foundations.FieldTheory.TranscendenceDegree.IntermediateClosedField

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_algebraicIndepOn_subset_isAlgebraic {R A : Type} [Field R] [Field A] [Algebra R A] (T : Set A) :
    ∃ s ⊆ T, AlgebraicIndepOn R id s ∧ ∀ a ∈ T, IsAlgebraic (Algebra.adjoin R s) a := by
  have hs0 : AlgebraicIndepOn R id (∅ : Set A) :=
    (algebraicIndependent_empty_iff R A).mpr (algebraMap R A).injective
  obtain ⟨u, -, hmax⟩ := exists_maximal_algebraicIndependent (R := R) ∅ T (Set.empty_subset _) hs0
  refine ⟨u, hmax.1.2, hmax.1.1, fun a ha => ?_⟩
  by_cases hau : a ∈ u
  · exact isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin hau⟩ : Algebra.adjoin R u)
  · by_contra htr
    have htr' : Transcendental (Algebra.adjoin R (id '' u)) (id a) := by
      rw [Set.image_id]
      exact htr
    have hins : AlgebraicIndepOn R id (insert a u) := hmax.1.1.insert htr'
    have := hmax.2 ⟨hins, Set.insert_subset ha hmax.1.2⟩ (Set.subset_insert a u)
    exact hau (this (Set.mem_insert a u))

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
