import Gln.ForMathlib.Height.Roots
import Gln.ForMathlib.NumberField.House.Bounds
import Gln.ForMathlib.Polynomial.Divisibility.Resultant

open Module Function Real Matrix IsDedekindDomain

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem Place.abs_le_house_pow (w : Place K) {x : K} (hx : IsIntegral ℤ x) :
    w.abs x ≤ house x ^ w.arch := by
  cases w with
  | infinite v => simpa using v.le_house x
  | finite v => simpa using Place.abs_finite_le_one_of_isIntegral v hx

theorem absLogHeight₁_le_of_house_le {x : K} (integral : IsIntegral ℤ x) {t : ℝ} (ht : 0 ≤ t)
    (house_le : house x ≤ exp t) : absLogHeight₁ x ≤ t := by
  simpa using absLogHeight₁_le_placeAverage (fun w ↦ by positivity) fun w ↦
    (w.abs_le_house_pow integral).trans (w.pow_arch_le_exp (house_nonneg x) house_le)

end NumberField
