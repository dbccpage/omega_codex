import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.RationalFunctionBasis

noncomputable section

universe u

namespace PadicSections
namespace V

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

theorem integralClosureTable_aeval_ne_zero {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (p : Polynomial L) (hp : p ≠ 0) : aeval t.x p ≠ 0 := by
  intro h
  apply hp
  have hli : LinearIndependent L (fun a : ℕ => t.x ^ a) := by
    have := t.indep.comp (fun a : ℕ => (a, (0 : Fin (t.m + 1)))) (fun a b h => (Prod.ext_iff.1 h).1)
    simpa [Function.comp_def, t.rel.1] using this
  ext a
  rw [coeff_zero]
  have hs := aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree) t.x
  rw [h] at hs
  by_cases ha : a < p.natDegree + 1
  · exact linearIndependent_iff'.1 hli _ _ hs.symm a (Finset.mem_range.2 ha)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem integralClosureTable_aeval_surjective {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL) :
    Function.Surjective (Polynomial.aeval (R := L)
      (⟨t.x, Algebra.self_mem_adjoin_singleton L t.x⟩ : Algebra.adjoin L {t.x})) := by
  rintro ⟨a, ha⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := ha
  refine ⟨p, Subtype.ext ?_⟩
  exact (Polynomial.aeval_algHom_apply (Algebra.adjoin L {t.x}).val _ p).symm

theorem table_integralClosure_isDedekindDomain {L FL : Type u} [Field L] [CharZero L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL) : IsDedekindDomain (integralClosure (Algebra.adjoin L {t.x}) FL) := by
  have : IsPrincipalIdealRing (Algebra.adjoin L {t.x}) :=
    IsPrincipalIdealRing.of_surjective _ (integralClosureTable_aeval_surjective t)
  have : CharZero (IntermediateField.adjoin L {t.x}) :=
    charZero_of_injective_algebraMap (algebraMap L (IntermediateField.adjoin L {t.x})).injective
  have : FiniteDimensional (IntermediateField.adjoin L {t.x}) FL :=
    Module.Finite.of_basis (TableRatFuncBasis t)
  exact integralClosure.isDedekindDomain (Algebra.adjoin L {t.x}) (IntermediateField.adjoin L {t.x}) FL

theorem finiteType_integralClosure_table {L FL : Type u} [Field L] [CharZero L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL) : Algebra.FiniteType L (integralClosure (Algebra.adjoin L {t.x}) FL) := by
  have : IsPrincipalIdealRing (Algebra.adjoin L {t.x}) :=
    IsPrincipalIdealRing.of_surjective _ (integralClosureTable_aeval_surjective t)
  have : CharZero (IntermediateField.adjoin L {t.x}) :=
    charZero_of_injective_algebraMap (algebraMap L (IntermediateField.adjoin L {t.x})).injective
  have : FiniteDimensional (IntermediateField.adjoin L {t.x}) FL :=
    Module.Finite.of_basis (TableRatFuncBasis t)
  have hR : Algebra.FiniteType L (Algebra.adjoin L {t.x}) :=
    Algebra.FiniteType.of_surjective _ (integralClosureTable_aeval_surjective t)
  have : Module.Finite (Algebra.adjoin L {t.x}) (integralClosure (Algebra.adjoin L {t.x}) FL) :=
    IsIntegralClosure.finite (Algebra.adjoin L {t.x}) (IntermediateField.adjoin L {t.x}) FL
      (integralClosure (Algebra.adjoin L {t.x}) FL)
  exact Algebra.FiniteType.trans hR inferInstance

end V
end PadicSections
