import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RationalPoints

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

variable {k : Type} {F : Type} [Field k] [Field F] [Algebra k F] {q N m n : ℕ} {b : Fin q → F}

theorem jet_relations_of_point (ε : GeneratedSubalgebra k b →ₐ[k] k) (εj : Fin N → (GeneratedSubalgebra k b →ₐ[k] k)) (α : Fin m → k) (β : k)
    (ph : Fin m → GeneratedSubalgebra k b) (jp : Fin n → Fin m → GeneratedSubalgebra k b) (r0 : Fin m)
    (σw : Fin N → Fin q) (σp : Fin N → Fin N → Fin q)
    (hk : ∀ x ∈ JetRelationSet k b ph jp r0 σw σp, CopiesEvaluationHom k b ε εj α β x = 0) :
    α r0 = 1 ∧ (∀ j i, ∑ r, α r * εj j (jp i r) = 0) ∧ (∑ r, α r * ε (ph r) = 0) ∧
    (∀ j, εj j ⟨b (σw j), Algebra.subset_adjoin ⟨σw j, rfl⟩⟩ ≠
        ε ⟨b (σw j), Algebra.subset_adjoin ⟨σw j, rfl⟩⟩) ∧
    (∀ i j, i < j → εj i ⟨b (σp i j), Algebra.subset_adjoin ⟨σp i j, rfl⟩⟩ ≠
        εj j ⟨b (σp i j), Algebra.subset_adjoin ⟨σp i j, rfl⟩⟩) := by
  classical
  have hB := hk _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
  rw [map_sub, copiesEvaluationHom_VGcf, map_one, sub_eq_zero] at hB
  have hD := hk _ (Or.inl (Or.inr rfl))
  rw [map_sum] at hD
  simp only [map_mul, copiesEvaluationHom_VGcf, copiesEvaluationHom_C] at hD
  have hE := hk _ (Or.inr rfl)
  have hX : ∀ s : Fin q, GeneratedSubalgebraPresentation k b (X s) = ⟨b s, Algebra.subset_adjoin ⟨s, rfl⟩⟩ := fun s => by
    simp [GeneratedSubalgebraPresentation]
  rw [map_sub, map_mul, copiesEvaluationHom_inverseVariable, map_one, sub_eq_zero, CopyDifferenceProduct, map_mul, map_prod, map_prod] at hE
  simp only [map_sub, copiesEvaluationHom_copy, copiesEvaluationHom_C, hX, map_prod, apply_ite (CopiesEvaluationHom k b ε εj α β),
    map_one] at hE
  have hne := right_ne_zero_of_mul_eq_one hE
  have h1 := left_ne_zero_of_mul hne
  have h2 := right_ne_zero_of_mul hne
  refine ⟨hB, fun j i => ?_, hD, fun j => ?_, fun i j hij => ?_⟩
  · have hC := hk _ (Or.inl (Or.inl (Or.inr ⟨j, i, rfl⟩)))
    rw [map_sum] at hC
    simpa only [map_mul, copiesEvaluationHom_VGcf, copiesEvaluationHom_copy, generatedSubalgebraPresentation_pre] using hC
  · exact sub_ne_zero.1 (Finset.prod_ne_zero_iff.1 h1 j (Finset.mem_univ _))
  · have := Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ _)) j
      (Finset.mem_univ _)
    rw [if_pos hij] at this
    exact sub_ne_zero.1 this

end G
end PadicSections

end
