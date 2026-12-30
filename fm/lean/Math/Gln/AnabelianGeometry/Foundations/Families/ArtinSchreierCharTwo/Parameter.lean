import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.LiftEndomorphism

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

section
variable (F : Type) [Field F] [Fintype F]

def affineParamRatFunc (c d : F) : RatFunc F := algebraMap F (RatFunc F) c + algebraMap F (RatFunc F) d * RatFunc.X

theorem affineParam_eq_algebraMap (c d : F) :
    algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F) =
      algebraMap (RatFunc F) (RatFuncClosure F) (affineParamRatFunc F c d) := by
  unfold affineParamRatFunc HE.ratFuncVariableInClosure
  rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

theorem affineParam_ne_zero (c d : F) (hd : d ≠ 0) :
    algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F) ≠ 0 := by
  rw [affineParam_eq_algebraMap, Ne, map_eq_zero_iff _ (algebraMap (RatFunc F) (RatFuncClosure F)).injective]
  intro h
  have e : affineParamRatFunc F c d = algebraMap F[X] (RatFunc F) (C c + C d * X) := by
    unfold affineParamRatFunc
    rw [map_add, map_mul, RatFunc.algebraMap_X, ← artinSchreierLiftEnd_C, ← artinSchreierLiftEnd_C]
  rw [e, map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))] at h
  have := congrArg (fun q => Polynomial.coeff q 1) h
  simp at this
  exact hd this

theorem galois_fixes_affineParam (c d : F) (g : HE.GK (RatFunc F)) :
    (g : RatFuncClosure F →+* RatFuncClosure F) (algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F)) =
      algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F) := by
  rw [affineParam_eq_algebraMap]; exact g.commutes _

theorem galois_fixes_baseField (x : F) (g : HE.GK (RatFunc F)) :
    (g : RatFuncClosure F →+* RatFuncClosure F) (algebraMap F (RatFuncClosure F) x) = algebraMap F (RatFuncClosure F) x := by
  change g (algebraMap F (RatFuncClosure F) x) = _
  rw [IsScalarTower.algebraMap_apply F (RatFunc F) (RatFuncClosure F)]
  exact g.commutes _

theorem algebraMap_unit_cube_ne_zero (u : Fˣ) : algebraMap F (RatFuncClosure F) ((u : F) ^ 3) ≠ 0 :=
  (_root_.map_ne_zero _).2 (pow_ne_zero _ u.ne_zero)

theorem algebraMap_unit_cube_pow_twentyOne (hF : Fintype.card F = 64) (u : Fˣ) : (algebraMap F (RatFuncClosure F) ((u : F) ^ 3)) ^ 21 = 1 := by
  rw [← map_pow, ← pow_mul, show 3 * 21 = Fintype.card F - 1 by rw [hF],
    FiniteField.pow_card_sub_one_eq_one _ u.ne_zero, map_one]

end

end G
end PadicSections
