import Gln.ArtinConjecture.GaloisFields.Families.FixedComponent.UnramifiedFixedPoint
import Gln.ArtinConjecture.GaloisFields.Families.FixedComponent.OccurringPoints
import Gln.ArtinConjecture.GaloisFields.Families.Bases.UnobstructedEtaleLocus
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.EtaleComponentOfUnibranch
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (b : Bse D c) {C : Cx D c H}

def levelwiseGaloisAlgHom {a : AbsGaloisRat} (ha : GalK D a) : bT D c →ₐ[bS D c] bT D c :=
  { levelwiseGaloisAction ha with commutes' := fun s => levelwiseGaloisAction_levelwiseAlgebraMap ha s }

def σT {a : AbsGaloisRat} (ha : GalK D a) : b.T →ₐ[b.A] b.T :=
  Algebra.TensorProduct.map (AlgHom.id b.A b.A) (levelwiseGaloisAlgHom ha)

theorem σT_incl {a : AbsGaloisRat} (ha : GalK D a) (t : bT D c) : σT b ha (b.incl t) = b.incl (levelwiseGaloisAction ha t) := by
  show Algebra.TensorProduct.map _ _ ((1 : b.A) ⊗ₜ t) = (1 : b.A) ⊗ₜ levelwiseGaloisAction ha t
  rw [Algebra.TensorProduct.map_tmul]
  rfl

variable {b}

theorem xi_stable (hC : C.FamilyComplexHypotheses) {a : AbsGaloisRat} (ha : GalK D a) {x : b.T} (hx : x ∈ b.OccurringPointsIdeal C) : σT b ha x ∈ b.OccurringPointsIdeal C := by
  refine Submodule.mem_sInf.2 fun P hP => ?_
  obtain ⟨L, hL, y, rfl, hy⟩ := hP
  have e : (y.comp (σT b ha).toRingHom).comp b.incl = (y.comp b.incl).comp (levelwiseGaloisAction ha) :=
    RingHom.ext fun t => by
      show y (σT b ha (b.incl t)) = y (b.incl (levelwiseGaloisAction ha t))
      rw [σT_incl]
  have hy' : C.OccursInDegree D.β ((y.comp (σT b ha).toRingHom).comp b.incl) := by
    rw [e]
    exact occurs_comp_levelwiseGaloisAction C hC (y.comp b.incl) ha hy
  exact Submodule.mem_sInf.1 hx _ ⟨L, hL, _, rfl, hy'⟩

def σX (hC : C.FamilyComplexHypotheses) {a : AbsGaloisRat} (ha : GalK D a) : b.X C →ₐ[b.A] b.X C :=
  Ideal.Quotient.liftₐ (b.OccurringPointsIdeal C) ((Ideal.Quotient.mkₐ b.A (b.OccurringPointsIdeal C)).comp (σT b ha))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.2 (xi_stable hC ha hx))

theorem σX_mk (hC : C.FamilyComplexHypotheses) {a : AbsGaloisRat} (ha : GalK D a) (x : b.T) :
    σX hC ha (Ideal.Quotient.mk (b.OccurringPointsIdeal C) x) = Ideal.Quotient.mk (b.OccurringPointsIdeal C) (σT b ha x) := rfl

theorem y_fix (hC : C.FamilyComplexHypotheses) {a : AbsGaloisRat} (ha : GalK D a) {L : Type} [Field L] (y : b.X C →+* L)
    (hinv : InvAt a (b.pt C y)) (x : b.X C) : y (σX hC ha x) = y x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r t =>
    rw [ArtinGaloisProofs.f6_64.tmul_eq, map_mul, map_mul, map_mul, map_mul, σX_mk, σX_mk, σT_incl, AlgHom.commutes]
    congr 1
    exact hinv t (levelwiseGaloisAction ha t) (actRel_levelwiseGaloisAction ha t)
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, map_add]

theorem quot_local {A X : Type} [CommRing A] [CommRing X] [Algebra A X] [ArtinSoluble.CA.IsNormalCompleteNoetherianLocal A]
    [Module.Finite A X] (Q : Ideal X) [Q.IsPrime] : IsLocalRing (X ⧸ Q) := by
  have hf1 : (algebraMap A X).Finite := RingHom.finite_algebraMap.2 inferInstance
  have hf2 := (RingHom.Finite.of_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective).comp hf1
  have := ArtinSoluble.CA.isCNL_of_finite_of_isDomain _ hf2
  infer_instance

end ArtinGaloisProofs.EtaleComponentOfUnibranch
