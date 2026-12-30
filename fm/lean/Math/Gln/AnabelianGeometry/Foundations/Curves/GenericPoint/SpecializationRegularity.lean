import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RationalPoints
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial PadicSections.B

variable {k F K₁ : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]
  {q N m n : ℕ} {b : Fin q → F}

theorem map_mem_place_of_generators_mem (P : HPlace k K₁) (φ : GeneratedSubalgebra k b →ₐ[k] K₁)
    (h : ∀ s, φ ⟨b s, Algebra.subset_adjoin ⟨s, rfl⟩⟩ ∈ P.1) : ∀ a : GeneratedSubalgebra k b, φ a ∈ P.1 := by
  have key : ∀ (x : F) (hx : x ∈ GeneratedSubalgebra k b), φ ⟨x, hx⟩ ∈ P.1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact h s
    | algebraMap c =>
      have e : (⟨algebraMap k F c, Subalgebra.algebraMap_mem _ c⟩ : GeneratedSubalgebra k b) = algebraMap k _ c := rfl
      rw [e, AlgHom.commutes]; exact P.2.1 c
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : GeneratedSubalgebra k b) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, map_add]; exact P.1.add_mem _ _ ihx ihy
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : GeneratedSubalgebra k b) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [e, map_mul]; exact P.1.mul_mem _ _ ihx ihy
  exact fun a => key a a.2

def PlaceSubalgebra₃ (P : HPlace k K₁) : Subalgebra k K₁ where
  carrier := P.1
  mul_mem' := fun ha hb => P.1.mul_mem _ _ ha hb
  add_mem' := fun ha hb => P.1.add_mem _ _ ha hb
  algebraMap_mem' := P.2.1

variable {ph : Fin m → GeneratedSubalgebra k b} {jp : Fin n → Fin m → GeneratedSubalgebra k b} {r0 : Fin m}
  {σw : Fin N → Fin q} {σp : Fin N → Fin N → Fin q}

theorem jetRelation_quotient_map_mem_place (P : HPlace k K₁) (G : JetRelationRing k b ph jp r0 σw σp →+* K₁)
    (hX : ∀ v, G (Ideal.Quotient.mk _ (X v)) ∈ P.1)
    (hC : ∀ a : GeneratedSubalgebra k b, G (Ideal.Quotient.mk _ (C a)) ∈ P.1) :
    ∀ p : CopiesPolynomialRing k b N m, G (Ideal.Quotient.mk (Ideal.span (JetRelationSet k b ph jp r0 σw σp)) p) ∈ P.1 := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p p' hp hp' => rw [RingHom.map_add, RingHom.map_add]; exact P.1.add_mem _ _ hp hp'
  | mul_X p v hp => rw [RingHom.map_mul, RingHom.map_mul]; exact P.1.mul_mem _ _ hp (hX v)

theorem valueAtPlace_jetRelation_quotient_map (hK : IsFunField k K₁) (P : HPlace k K₁) (G : JetRelationRing k b ph jp r0 σw σp →+* K₁)
    (hX : ∀ v, G (Ideal.Quotient.mk _ (X v)) ∈ P.1)
    (hCr : ∀ a : GeneratedSubalgebra k b, G (Ideal.Quotient.mk _ (C a)) ∈ P.1)
    (ε : GeneratedSubalgebra k b →ₐ[k] k) (εj : Fin N → (GeneratedSubalgebra k b →ₐ[k] k)) (α : Fin m → k) (β : k)
    (hC : ∀ a, ValueAtPlace₂ hK P (G (Ideal.Quotient.mk _ (C a))) = ε a)
    (hXv : ∀ v, ValueAtPlace₂ hK P (G (Ideal.Quotient.mk _ (X v))) =
      Sum.elim (fun js => εj js.1 ⟨b js.2, Algebra.subset_adjoin ⟨js.2, rfl⟩⟩)
        (Sum.elim α fun _ => β) v) :
    ∀ p : CopiesPolynomialRing k b N m,
      ValueAtPlace₂ hK P (G (Ideal.Quotient.mk (Ideal.span (JetRelationSet k b ph jp r0 σw σp)) p)) =
        CopiesEvaluationHom k b ε εj α β p := by
  have hreg := jetRelation_quotient_map_mem_place P G hX hCr
  let ev := ValueAtPlaceAlgHom hK P (PlaceSubalgebra₃ P) (fun a ha => ha)
  let G' : CopiesPolynomialRing k b N m →+* PlaceSubalgebra₃ P :=
    ((G.comp (Ideal.Quotient.mk _)).codRestrict (PlaceSubalgebra₃ P).toSubring hreg)
  let χP : CopiesPolynomialRing k b N m →+* k := ev.toRingHom.comp G'
  have : χP = CopiesEvaluationHom k b ε εj α β := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [copiesEvaluationHom_C]
      exact hC a
    · intro v
      simp only [CopiesEvaluationHom, coe_eval₂Hom, eval₂_X]
      exact hXv v
  intro p
  exact congrArg (fun φ => φ p) this

end G
end PadicSections

end
