import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.InertiaStatements

namespace PadicSections
namespace G

open Polynomial

theorem mem_adjoin_of_mem_constantsAdjoinFinset (p : ℕ) (E A : Type) [Field E] [Field A] [Algebra E A]
    (s : Finset A) {x : A} (hx : x ∈ ConstantsAdjoinFinset p E A s) :
    x ∈ IntermediateField.adjoin (ConstantsAdjoinFinset p E A ∅) (s : Set A) := by
  have hle : ConstantsAdjoinFinset p E A s ≤
      (IntermediateField.adjoin (ConstantsAdjoinFinset p E A ∅) (s : Set A)).restrictScalars E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro a (ha | ha)
    · have hL : a ∈ ConstantsAdjoinFinset p E A ∅ := IntermediateField.subset_adjoin E _ (Or.inl ha)
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      have h2 := (IntermediateField.adjoin (ConstantsAdjoinFinset p E A ∅) (s : Set A)).algebraMap_mem
        (⟨a, hL⟩ : ConstantsAdjoinFinset p E A ∅)
      exact h2
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin _ _ ha
  exact hle hx

theorem exists_uniform_degree_bound_constantsAdjoin (p : ℕ) (E A : Type) [Field E] [Field A] [Algebra E A]
    [Algebra.IsAlgebraic E A] (s : Finset A) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ x ∈ ConstantsAdjoinFinset p E A s, ∃ f : A[X], f ≠ 0 ∧ f.eval x = 0 ∧
      f.natDegree ≤ D ∧ ∀ i, f.coeff i ∈ ConstantsAdjoinFinset p E A ∅ := by
  set L := ConstantsAdjoinFinset p E A ∅
  set F := IntermediateField.adjoin L (s : Set A)
  have hint : ∀ a : A, IsIntegral L a := fun a =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := E) a).isIntegral).tower_top
  have : FiniteDimensional L F :=
    IntermediateField.finiteDimensional_adjoin (fun a _ => hint a)
  refine ⟨Module.finrank L F, Module.finrank_pos, ?_⟩
  intro x hx
  have hxF : x ∈ F := mem_adjoin_of_mem_constantsAdjoinFinset p E A s hx
  refine ⟨(minpoly L x).map (algebraMap L A), ?_, ?_, ?_, ?_⟩
  · exact Polynomial.map_ne_zero (minpoly.ne_zero (hint x))
  · rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
  · rw [Polynomial.natDegree_map]
    have h1 := minpoly.natDegree_le (A := L) (⟨x, hxF⟩ : F)
    rwa [IntermediateField.minpoly_eq] at h1
  · intro i
    rw [Polynomial.coeff_map]
    exact ((minpoly L x).coeff i).2

end G
end PadicSections
