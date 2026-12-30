import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Cyclotomic

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F : Type} [Field F] [Fintype F]
set_option linter.unusedSectionVars false

def valuationRestrictRatFunc (w : ValuationSubring (HE.Cl (RatFunc F))) :=
  w.valuation.comap (algebraMap (RatFunc F) (HE.Cl (RatFunc F)))

theorem valuationRestrictRatFunc_apply (w : ValuationSubring (HE.Cl (RatFunc F))) (y : RatFunc F) :
    valuationRestrictRatFunc w y = w.valuation (algebraMap (RatFunc F) (HE.Cl (RatFunc F)) y) := rfl

theorem valuationRestrictRatFunc_const_eq_one (w : ValuationSubring (HE.Cl (RatFunc F))) (a : F) (ha : a ≠ 0) :
    valuationRestrictRatFunc w (algebraMap F (RatFunc F) a) = 1 := by
  have h : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
  have h2 : 1 < Fintype.card F := Fintype.one_lt_card
  exact eq_one_of_pow_eq_one_linearOrderedWithZero _ (Fintype.card F - 1) (by omega)
    (by rw [← map_pow, ← map_pow, h, map_one, map_one])

theorem valuationRestrictRatFunc_const_le_one (w : ValuationSubring (HE.Cl (RatFunc F))) (a : F) :
    valuationRestrictRatFunc w (algebraMap F (RatFunc F) a) ≤ 1 := by
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]; exact zero_le
  · rw [valuationRestrictRatFunc_const_eq_one w a ha]

theorem valuationRestrictRatFunc_X_sub_C (t₀ : F) (w : ValuationSubring (HE.Cl (RatFunc F))) :
    valuationRestrictRatFunc w (algebraMap F[X] (RatFunc F) (X - C t₀)) =
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) := by
  rw [valuationRestrictRatFunc_apply, map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  rfl

theorem valuationRestrictRatFunc_polynomial_le (t₀ : F) (w : ValuationSubring (HE.Cl (RatFunc F)))
    (hw : w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1) (S : F[X]) :
    valuationRestrictRatFunc w (algebraMap F[X] (RatFunc F) S) ≤ 1 := by
  have hX : valuationRestrictRatFunc w (RatFunc.X : RatFunc F) ≤ 1 := by
    have e : (RatFunc.X : RatFunc F) = algebraMap F[X] (RatFunc F) (X - C t₀) +
        algebraMap F (RatFunc F) t₀ := by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (valuationRestrictRatFunc_const_le_one w t₀))
    rw [valuationRestrictRatFunc_X_sub_C]; exact le_of_lt hw
  induction S using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact le_trans (Valuation.map_add _ _ _) (max_le hp hq)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul, map_pow]
    calc valuationRestrictRatFunc w (algebraMap F (RatFunc F) a) * valuationRestrictRatFunc w RatFunc.X ^ n ≤ 1 * 1 := by
          apply mul_le_mul' (valuationRestrictRatFunc_const_le_one w a) (pow_le_one' hX n)
      _ = 1 := one_mul 1

theorem valuationRestrict_evalLt (t₀ : F) (w : ValuationSubring (HE.Cl (RatFunc F)))
    (hw : w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1) (S : F[X]) :
    valuationRestrictRatFunc w (algebraMap F[X] (RatFunc F) S - algebraMap F (RatFunc F) (S.eval t₀)) < 1 := by
  obtain ⟨S2, hS2⟩ := X_sub_C_dvd_sub_C_eval (a := t₀) (p := S)
  have e : algebraMap F[X] (RatFunc F) S - algebraMap F (RatFunc F) (S.eval t₀) =
      algebraMap F[X] (RatFunc F) (X - C t₀) * algebraMap F[X] (RatFunc F) S2 := by
    rw [← map_mul, ← hS2, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  rw [e, map_mul, valuationRestrictRatFunc_X_sub_C]
  calc w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) *
        valuationRestrictRatFunc w (algebraMap F[X] (RatFunc F) S2)
      ≤ w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) * 1 :=
        mul_le_mul_right (valuationRestrictRatFunc_polynomial_le t₀ w hw S2) _
    _ < 1 := by rw [mul_one]; exact hw

theorem valuationRestrict_unit (t₀ : F) (w : ValuationSubring (HE.Cl (RatFunc F)))
    (hw : w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1) (S : F[X])
    (hS : S.eval t₀ ≠ 0) : valuationRestrictRatFunc w (algebraMap F[X] (RatFunc F) S) = 1 := by
  have e : algebraMap F[X] (RatFunc F) S =
      (algebraMap F[X] (RatFunc F) S - algebraMap F (RatFunc F) (S.eval t₀)) +
        algebraMap F (RatFunc F) (S.eval t₀) := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [valuationRestrictRatFunc_const_eq_one w _ hS]; exact valuationRestrict_evalLt t₀ w hw S),
    valuationRestrictRatFunc_const_eq_one w _ hS]

end G
end PadicSections
