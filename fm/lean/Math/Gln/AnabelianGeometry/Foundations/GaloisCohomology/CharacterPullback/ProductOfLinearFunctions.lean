import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompatibleExponents.PrimePowerMinusOne

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData

theorem zz_sub_algebraMap_ne_zero {F : Type} [Field F] (b : F) :
    (ratFuncVariableInClosure : Cl (RatFunc F)) - algebraMap F (Cl (RatFunc F)) b ≠ 0 := by
  intro h
  have e : algebraMap (RatFunc F) (Cl (RatFunc F))
      (algebraMap (Polynomial F) (RatFunc F) (Polynomial.X - Polynomial.C b)) = 0 := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_sub, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply]
    exact h
  rw [map_eq_zero] at e
  exact Polynomial.X_sub_C_ne_zero b (IsFractionRing.injective (Polynomial F) (RatFunc F) (e.trans (map_zero _).symm))

theorem fF_ne_zero {F : Type} [Field F] (c : F) (w : Fin 3) : fF c w ≠ 0 := by
  fin_cases w
  · show ratFuncVariableInClosure ≠ 0; simpa using zz_sub_algebraMap_ne_zero (F := F) 0
  · show ratFuncVariableInClosure - 1 ≠ 0; simpa using zz_sub_algebraMap_ne_zero (F := F) 1
  · exact zz_sub_algebraMap_ne_zero c

theorem algebraMap_fz_eq_prod_fF_pow {F : Type} [Field F] (c : F) (e : Fin 3 → ℕ) :
    algebraMap (RatFunc F) (Cl (RatFunc F)) (fz F c e) = ∏ w, fF c w ^ e w := by
  rw [Fin.prod_univ_three]
  simp only [fz, fF, ratFuncVariableInClosure, map_mul, map_pow, map_sub, map_one, ← RatFunc.algebraMap_eq_C,
    ← IsScalarTower.algebraMap_apply]

end LFunctionModPrime
end G
end PadicSections
