import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LogarithmicDerivative.GeometricSeries

namespace PadicSections
namespace G
namespace CharpolyRevLogDerivative

open PowerSeries

theorem trace_coeff {R J : Type} [CommRing R] [Fintype J] [DecidableEq J] (M : Matrix J J R) (m : ℕ) :
    PowerSeries.coeff m (geo M * M.map PowerSeries.C).trace = (M ^ (m + 1)).trace := by
  rw [Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, map_sum, pow_succ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, PowerSeries.coeff_mul_C, geo_apply, PowerSeries.coeff_mk]

theorem X_trace {R J : Type} [CommRing R] [Fintype J] [DecidableEq J] (M : Matrix J J R) :
    (PowerSeries.X : PowerSeries R) * -(geo M * M.map PowerSeries.C).trace =
      PowerSeries.mk fun n => if n = 0 then 0 else -(M ^ n).trace := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk]
  cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul]; simp
  | succ m => rw [PowerSeries.coeff_succ_X_mul, map_neg, trace_coeff]; simp

end CharpolyRevLogDerivative
end G
end PadicSections
