import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Ring

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] {q N m : ℕ} (b : Fin q → F)

def CopiesEvaluationHom (ε : GeneratedSubalgebra k b →ₐ[k] k) (εj : Fin N → (GeneratedSubalgebra k b →ₐ[k] k)) (α : Fin m → k) (β : k) :
    CopiesPolynomialRing k b N m →+* k :=
  eval₂Hom ε.toRingHom
    (Sum.elim (fun js => εj js.1 ⟨b js.2, Algebra.subset_adjoin ⟨js.2, rfl⟩⟩) (Sum.elim α fun _ => β))

variable {k b}
variable (ε : GeneratedSubalgebra k b →ₐ[k] k) (εj : Fin N → (GeneratedSubalgebra k b →ₐ[k] k)) (α : Fin m → k) (β : k)

theorem copiesEvaluationHom_C (a : GeneratedSubalgebra k b) : CopiesEvaluationHom k b ε εj α β (C a) = ε a := by
  simp [CopiesEvaluationHom]

theorem copiesEvaluationHom_copy (j : Fin N) (p : MvPolynomial (Fin q) k) :
    CopiesEvaluationHom k b ε εj α β (CopyEmbedding k b j p) = εj j (GeneratedSubalgebraPresentation k b p) := by
  have : (CopiesEvaluationHom k b ε εj α β).comp (CopyEmbedding k b j).toRingHom =
      (εj j).toRingHom.comp (GeneratedSubalgebraPresentation k b).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
        MvPolynomial.algebraMap_apply, copiesEvaluationHom_C, AlgHom.commutes, AlgHom.commutes]
    · intro s
      simp [CopyEmbedding, GeneratedSubalgebraPresentation, CopiesEvaluationHom]
  exact congrArg (fun φ => φ p) this

theorem copiesEvaluationHom_VGcf (r : Fin m) : CopiesEvaluationHom k b ε εj α β (CoefficientVariable k b r) = α r := by
  simp [CopiesEvaluationHom, CoefficientVariable]

theorem copiesEvaluationHom_inverseVariable : CopiesEvaluationHom k b ε εj α β (InverseVariable k b) = β := by
  simp [CopiesEvaluationHom, InverseVariable]

end G
end PadicSections

end
