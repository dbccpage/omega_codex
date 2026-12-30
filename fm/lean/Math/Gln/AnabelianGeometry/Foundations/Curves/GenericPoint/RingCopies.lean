import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Ring

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]
  {q N m n : ℕ} {b : Fin q → F} {ph : Fin m → GeneratedSubalgebra k b} {jp : Fin n → Fin m → GeneratedSubalgebra k b} {r0 : Fin m}
  {σw : Fin N → Fin q} {σp : Fin N → Fin N → Fin q}

theorem jetRelationSet_copy (j : Fin N) {p : MvPolynomial (Fin q) k} (hp : p ∈ RingHom.ker (GeneratedSubalgebraPresentation k b)) :
    Ideal.Quotient.mk (Ideal.span (JetRelationSet k b ph jp r0 σw σp)) (CopyEmbedding k b j p) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, p, hp, rfl⟩)))))

def CopyRingHom (G : JetRelationRing k b ph jp r0 σw σp →+* K₁) (j : Fin N) : GeneratedSubalgebra k b →+* K₁ :=
  (GeneratedSubalgebraPresentation k b).toRingHom.liftOfSurjective (generatedSubalgebraPresentation_surj k b)
    ⟨G.comp ((Ideal.Quotient.mk _).comp (CopyEmbedding k b j).toRingHom), fun p hp => by
      rw [RingHom.mem_ker] at hp ⊢
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [jetRelationSet_copy j (RingHom.mem_ker.2 hp), map_zero]⟩

theorem copyRingHom_pi (G : JetRelationRing k b ph jp r0 σw σp →+* K₁) (j : Fin N) (p : MvPolynomial (Fin q) k) :
    CopyRingHom G j (GeneratedSubalgebraPresentation k b p) =
      G (Ideal.Quotient.mk (Ideal.span (JetRelationSet k b ph jp r0 σw σp)) (CopyEmbedding k b j p)) :=
  (GeneratedSubalgebraPresentation k b).toRingHom.liftOfSurjective_comp_apply (generatedSubalgebraPresentation_surj k b) _ p

def CopyAlgHom (G : JetRelationRing k b ph jp r0 σw σp →+* K₁) (y : F →ₐ[k] K₁)
    (hG : ∀ a : GeneratedSubalgebra k b, G (algebraMap (GeneratedSubalgebra k b) _ a) = y a) (j : Fin N) : GeneratedSubalgebra k b →ₐ[k] K₁ :=
  { CopyRingHom G j with
    commutes' := fun c => by
      have e : algebraMap k (GeneratedSubalgebra k b) c = GeneratedSubalgebraPresentation k b (C c) := ((GeneratedSubalgebraPresentation k b).commutes c).symm
      change CopyRingHom G j (algebraMap k (GeneratedSubalgebra k b) c) = _
      rw [e, copyRingHom_pi, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        MvPolynomial.algebraMap_apply]
      have := hG (algebraMap k (GeneratedSubalgebra k b) c)
      change G (Ideal.Quotient.mk _ (C (algebraMap k (GeneratedSubalgebra k b) c))) = _ at this
      rw [this]
      exact y.commutes c }

theorem copyAlgHom_pi (G : JetRelationRing k b ph jp r0 σw σp →+* K₁) (y : F →ₐ[k] K₁)
    (hG : ∀ a : GeneratedSubalgebra k b, G (algebraMap (GeneratedSubalgebra k b) _ a) = y a) (j : Fin N) (p : MvPolynomial (Fin q) k) :
    CopyAlgHom G y hG j (GeneratedSubalgebraPresentation k b p) =
      G (Ideal.Quotient.mk (Ideal.span (JetRelationSet k b ph jp r0 σw σp)) (CopyEmbedding k b j p)) :=
  copyRingHom_pi G j p

end G
end PadicSections

end
