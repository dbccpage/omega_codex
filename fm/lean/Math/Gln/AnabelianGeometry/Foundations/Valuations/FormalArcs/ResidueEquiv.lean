import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.ArcFieldEquiv

theorem exists_equiv {ka A R kb : Type} [Field ka] [CommRing A] [Algebra ka A] [Field R] [Field kb]
    [IsAlgClosed R] [IsAlgClosed kb] [Algebra ka R] [Algebra ka kb]
    [Algebra.IsAlgebraic ka R] [Algebra.IsAlgebraic ka kb]
    (t : A →ₐ[ka] R) (z : A →ₐ[ka] kb) (hker : RingHom.ker z ≤ RingHom.ker t)
    (hmax : (RingHom.ker z).IsMaximal) :
    ∃ e : R ≃+* kb, ∀ x, e (t x) = z x := by
  let I := RingHom.ker z
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  let tq : A ⧸ I →+* R := Ideal.Quotient.lift I t.toRingHom (fun x hx => hker hx)
  let zq : A ⧸ I →+* kb := Ideal.Quotient.lift I z.toRingHom (fun x hx => hx)
  letI : Algebra (A ⧸ I) R := tq.toAlgebra
  letI : Algebra (A ⧸ I) kb := zq.toAlgebra
  haveI : IsScalarTower ka (A ⧸ I) R := IsScalarTower.of_algebraMap_eq (fun c => by
    show algebraMap ka R c = tq (Ideal.Quotient.mk I (algebraMap ka A c))
    exact (t.commutes c).symm)
  haveI : IsScalarTower ka (A ⧸ I) kb := IsScalarTower.of_algebraMap_eq (fun c => by
    show algebraMap ka kb c = zq (Ideal.Quotient.mk I (algebraMap ka A c))
    exact (z.commutes c).symm)
  haveI : Algebra.IsAlgebraic (A ⧸ I) R := Algebra.IsAlgebraic.tower_top (K := ka) (A ⧸ I)
  haveI : Algebra.IsAlgebraic (A ⧸ I) kb := Algebra.IsAlgebraic.tower_top (K := ka) (A ⧸ I)
  haveI : IsAlgClosure (A ⧸ I) R := ⟨inferInstance, inferInstance⟩
  haveI : IsAlgClosure (A ⧸ I) kb := ⟨inferInstance, inferInstance⟩
  let e := IsAlgClosure.equiv (A ⧸ I) R kb
  refine ⟨e.toRingEquiv, fun x => ?_⟩
  have h1 : t x = algebraMap (A ⧸ I) R (Ideal.Quotient.mk I x) := rfl
  have h2 : z x = algebraMap (A ⧸ I) kb (Ideal.Quotient.mk I x) := rfl
  rw [h1, h2]
  exact e.commutes _

end PadicSections.G.FunctionFieldLanglands.ArcFieldEquiv
