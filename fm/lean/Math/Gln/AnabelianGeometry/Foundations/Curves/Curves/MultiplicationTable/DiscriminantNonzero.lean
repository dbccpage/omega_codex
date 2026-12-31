import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.RationalFunctionBasis

noncomputable section

universe u

namespace PadicSections
namespace V

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

def TablePolyInAdjoinX {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (p : Polynomial L) : IntermediateField.adjoin L {t.x} :=
  ⟨p.eval₂ (algebraMap L FL) t.x,
    IntermediateField.algebra_adjoin_le_adjoin L {t.x} (eval_mem_adjoin_table_x t p)⟩

theorem tablePolyInAdjoinX_coe {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (p : Polynomial L) :
    algebraMap (IntermediateField.adjoin L {t.x}) FL (TablePolyInAdjoinX t p) =
      p.eval₂ (algebraMap L FL) t.x := rfl

theorem mul_eq_sum_smul_tableRatFuncBasis {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (i j : Fin (t.m + 1)) :
    t.om i * t.om j = ∑ k, TablePolyInAdjoinX t (t.c i j k) • TableRatFuncBasis t k := by
  rw [t.rel.2 i j]
  simp only [tableRatFuncBasis_apply]
  rfl

theorem trace_eq_sum_tablePolyInAdjoinX {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (l : Fin (t.m + 1)) :
    Algebra.trace (IntermediateField.adjoin L {t.x}) FL (t.om l) =
      ∑ k, TablePolyInAdjoinX t (t.c l k k) := by
  rw [Algebra.trace_eq_matrix_trace (TableRatFuncBasis t), Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, tableRatFuncBasis_apply,
    mul_eq_sum_smul_tableRatFuncBasis, Module.Basis.repr_sum_self]

theorem trace_mul_eq_sum_tablePolyInAdjoinX {L FL : Type u} [Field L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL) (i j : Fin (t.m + 1)) :
    Algebra.trace (IntermediateField.adjoin L {t.x}) FL (t.om i * t.om j) =
      ∑ l, TablePolyInAdjoinX t (t.c i j l) * ∑ k, TablePolyInAdjoinX t (t.c l k k) := by
  rw [mul_eq_sum_smul_tableRatFuncBasis, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, tableRatFuncBasis_apply, trace_eq_sum_tablePolyInAdjoinX, smul_eq_mul]

theorem discr_tableRatFuncBasis_eq_eval_tableDiscriminant {L FL : Type u} [Field L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL) :
    algebraMap (IntermediateField.adjoin L {t.x}) FL
        (Algebra.discr (IntermediateField.adjoin L {t.x}) (TableRatFuncBasis t)) =
      (TableDiscriminant t.c).eval₂ (algebraMap L FL) t.x := by
  rw [Algebra.discr_def, RingHom.map_det]
  have : (TableDiscriminant t.c).eval₂ (algebraMap L FL) t.x =
      (Polynomial.eval₂RingHom (algebraMap L FL) t.x) (TableDiscriminant t.c) := rfl
  have h2 : (Polynomial.eval₂RingHom (algebraMap L FL) t.x) (TableDiscriminant t.c) =
      ((Polynomial.eval₂RingHom (algebraMap L FL) t.x).mapMatrix
        (fun i j : Fin (t.m + 1) => ∑ l, t.c i j l * ∑ k, t.c l k k :
          Matrix (Fin (t.m + 1)) (Fin (t.m + 1)) (Polynomial L))).det :=
    RingHom.map_det _ _
  rw [this, h2]
  congr 1
  ext i j
  show algebraMap (IntermediateField.adjoin L {t.x}) FL
      (Algebra.traceMatrix (IntermediateField.adjoin L {t.x}) (TableRatFuncBasis t) i j) =
    (Polynomial.eval₂RingHom (algebraMap L FL) t.x) (∑ l, t.c i j l * ∑ k, t.c l k k)
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, tableRatFuncBasis_apply,
    tableRatFuncBasis_apply, trace_mul_eq_sum_tablePolyInAdjoinX]
  simp only [map_sum, map_mul, tablePolyInAdjoinX_coe, coe_eval₂RingHom]

theorem tableDiscriminant_ne_zero₂ {L FL : Type u} [Field L] [CharZero L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL) : TableDiscriminant t.c ≠ 0 := by
  intro h
  have : FiniteDimensional (IntermediateField.adjoin L {t.x}) FL :=
    Module.Finite.of_basis (TableRatFuncBasis t)
  have : CharZero (IntermediateField.adjoin L {t.x}) :=
    charZero_of_injective_algebraMap (algebraMap L (IntermediateField.adjoin L {t.x})).injective
  apply Algebra.discr_not_zero_of_basis (IntermediateField.adjoin L {t.x}) (TableRatFuncBasis t)
  apply (algebraMap (IntermediateField.adjoin L {t.x}) FL).injective
  rw [map_zero, discr_tableRatFuncBasis_eq_eval_tableDiscriminant t, h, eval₂_zero]

end V
end PadicSections
