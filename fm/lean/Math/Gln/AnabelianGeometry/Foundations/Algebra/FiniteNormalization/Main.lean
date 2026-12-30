import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part03
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteNormalization.PolynomialIntegralClosure

namespace PadicSections.G.Mv

open scoped nonZeroDivisors

theorem fN_of : FiniteTypeDomainPerfectFieldStatement := by
  intro k R E _ _ _ _ _ _ _ _ _ _ _
  classical
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin s) k
  letI : Algebra A R := g.toRingHom.toAlgebra
  letI : Algebra A E := ((algebraMap R E).comp g.toRingHom).toAlgebra
  haveI : IsScalarTower A R E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Finite A R := hfin
  haveI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hinj
  letI : Algebra (FractionRing A) (FractionRing R) := FractionRing.liftAlgebra A _
  haveI : FiniteDimensional (FractionRing A) (FractionRing R) :=
    Module.Finite.of_isLocalization A R A⁰
  letI : Algebra (FractionRing A) E :=
    ((algebraMap (FractionRing R) E).comp (algebraMap (FractionRing A) (FractionRing R))).toAlgebra
  haveI : IsScalarTower (FractionRing A) (FractionRing R) E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A (FractionRing A) E := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply (FractionRing A) (FractionRing R) E,
      ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing R),
      IsScalarTower.algebraMap_apply A R (FractionRing R),
      ← IsScalarTower.algebraMap_apply R (FractionRing R) E]
    rfl)
  haveI : FiniteDimensional (FractionRing A) E := Module.Finite.trans (FractionRing R) E
  have hA : Module.Finite A (integralClosure A E) := PadicSections.G.PolynomialIntegralClosure.core k s E
  have hiff : ∀ x : E, IsIntegral A x ↔ IsIntegral R x := fun x =>
    ⟨fun h => h.tower_top, fun h => isIntegral_trans x h⟩
  let e : integralClosure A E ≃ₗ[A] integralClosure R E :=
    { toFun := fun x => ⟨x.1, (hiff x.1).mp x.2⟩
      invFun := fun y => ⟨y.1, (hiff y.1).mpr y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : Module.Finite A (integralClosure R E) := Module.Finite.equiv e
  exact Module.Finite.of_restrictScalars_finite A R (integralClosure R E)

end PadicSections.G.Mv
