import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RationalPoints

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

variable {k : Type} {F : Type} [Field k] [Field F] [Algebra k F] {q N m n : ℕ} {b : Fin q → F}

theorem copiesEvaluationHom_kill (ε : GeneratedSubalgebra k b →ₐ[k] k) (εj : Fin N → (GeneratedSubalgebra k b →ₐ[k] k)) (α : Fin m → k) (β : k)
    (ph : Fin m → GeneratedSubalgebra k b) (jp : Fin n → Fin m → GeneratedSubalgebra k b) (r0 : Fin m)
    (σw : Fin N → Fin q) (σp : Fin N → Fin N → Fin q) (h1 : α r0 = 1)
    (h2 : ∀ j i, ∑ r, α r * εj j (jp i r) = 0) (h3 : ∑ r, α r * ε (ph r) = 0)
    (h4 : β * ((∏ j, (εj j ⟨b (σw j), Algebra.subset_adjoin ⟨σw j, rfl⟩⟩ -
        ε ⟨b (σw j), Algebra.subset_adjoin ⟨σw j, rfl⟩⟩)) *
      ∏ i, ∏ j, (if i < j then εj i ⟨b (σp i j), Algebra.subset_adjoin ⟨σp i j, rfl⟩⟩ -
        εj j ⟨b (σp i j), Algebra.subset_adjoin ⟨σp i j, rfl⟩⟩ else 1)) = 1) :
    ∀ x ∈ JetRelationSet k b ph jp r0 σw σp, CopiesEvaluationHom k b ε εj α β x = 0 := by
  intro x hx
  rcases hx with (((⟨j, p, hp, rfl⟩ | hB) | ⟨j, i, rfl⟩) | hD) | hE
  · rw [copiesEvaluationHom_copy, RingHom.mem_ker.1 hp, map_zero]
  · rw [Set.mem_singleton_iff] at hB; subst hB
    rw [map_sub, copiesEvaluationHom_VGcf, map_one, h1, sub_self]
  · rw [map_sum]
    simp only [map_mul, copiesEvaluationHom_VGcf, copiesEvaluationHom_copy, generatedSubalgebraPresentation_pre]
    exact h2 j i
  · rw [Set.mem_singleton_iff] at hD; subst hD
    rw [map_sum]
    simp only [map_mul, copiesEvaluationHom_VGcf, copiesEvaluationHom_C]
    exact h3
  · rw [Set.mem_singleton_iff] at hE; subst hE
    have hX : ∀ s : Fin q, GeneratedSubalgebraPresentation k b (X s) = ⟨b s, Algebra.subset_adjoin ⟨s, rfl⟩⟩ := fun s => by
      simp [GeneratedSubalgebraPresentation]
    rw [map_sub, map_mul, copiesEvaluationHom_inverseVariable, map_one, sub_eq_zero, CopyDifferenceProduct, map_mul, map_prod, map_prod]
    simp only [map_sub, copiesEvaluationHom_copy, copiesEvaluationHom_C, hX, map_prod, apply_ite (CopiesEvaluationHom k b ε εj α β), map_one]
    exact h4

theorem exists_jetRelationRing_point_extending (ε : GeneratedSubalgebra k b →ₐ[k] k) (εj : Fin N → (GeneratedSubalgebra k b →ₐ[k] k)) (α : Fin m → k) (β : k)
    (ph : Fin m → GeneratedSubalgebra k b) (jp : Fin n → Fin m → GeneratedSubalgebra k b) (r0 : Fin m)
    (σw : Fin N → Fin q) (σp : Fin N → Fin N → Fin q)
    (hk : ∀ x ∈ JetRelationSet k b ph jp r0 σw σp, CopiesEvaluationHom k b ε εj α β x = 0) :
    ∃ χ : JetRelationRing k b ph jp r0 σw σp →+* k, ∀ a : GeneratedSubalgebra k b,
      χ (algebraMap (GeneratedSubalgebra k b) (JetRelationRing k b ph jp r0 σw σp) a) = ε a := by
  have H : ∀ a ∈ Ideal.span (JetRelationSet k b ph jp r0 σw σp), CopiesEvaluationHom k b ε εj α β a = 0 := by
    intro a ha
    have hle : Ideal.span (JetRelationSet k b ph jp r0 σw σp) ≤ RingHom.ker (CopiesEvaluationHom k b ε εj α β) :=
      Ideal.span_le.2 fun x hx => RingHom.mem_ker.2 (hk x hx)
    exact RingHom.mem_ker.1 (hle ha)
  refine ⟨Ideal.Quotient.lift _ (CopiesEvaluationHom k b ε εj α β) H, fun a => ?_⟩
  change (Ideal.Quotient.lift _ (CopiesEvaluationHom k b ε εj α β) H)
    (Ideal.Quotient.mk _ (algebraMap (GeneratedSubalgebra k b) (CopiesPolynomialRing k b N m) a)) = ε a
  rw [Ideal.Quotient.lift_mk, MvPolynomial.algebraMap_eq, copiesEvaluationHom_C]

end G
end PadicSections

end
