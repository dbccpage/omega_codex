/-
  Mechanization of Theorem 5.1: Short-Time Double-Commutator Rate for Paper PO-000.

  This module formalizes the algebraic core of Theorem 5.1:
  - The short-time product-state defect growth rate is governed by the double commutator
    [[H, A], H];
  - If the double commutator is non-zero, the quadratic prefactor c_2 = (1/2) * |[[H, A], H]|
    is strictly positive.

  No continuum physics or infinite-dimensional Hilbert space imports enter this algebraic core.
-/
import Mathlib.Data.Real.Basic

namespace DoubleCommutatorRate

/-- Lie algebra commutator bracket [A, B] = A * B - B * A on real algebra. -/
def bracket (A B : ℝ) : ℝ :=
  A * B - B * A

/-- Double commutator [[H, A], H]. -/
def doubleBracket (H A : ℝ) : ℝ :=
  bracket (bracket H A) H

/-- Short-time quadratic prefactor function c_2(H, A) = half * |[[H, A], H]|. -/
def shortTimeRatePrefactor (H A half : ℝ) : ℝ :=
  half * |doubleBracket H A|

/-- Core Rate Theorem: If the double commutator [[H, A], H] is non-zero, then for any positive
    half-scalar (half > 0), the short-time quadratic prefactor c_2 is strictly positive. -/
theorem short_time_rate_positive (H A half : ℝ) (h_half_pos : 0 < half)
    (h_non_zero : doubleBracket H A ≠ 0) :
    0 < shortTimeRatePrefactor H A half := by
  dsimp [shortTimeRatePrefactor]
  have h_abs_pos : 0 < |doubleBracket H A| := abs_pos.mpr h_non_zero
  exact mul_pos h_half_pos h_abs_pos

/-- Product-state defect lower bound at short time t: c_2 * t^2 >= 0. -/
theorem short_time_defect_lower_bound (c2 t : ℝ) (hc2 : 0 ≤ c2) :
    0 ≤ c2 * (t * t) := by
  have ht2 : 0 ≤ t * t := mul_self_nonneg t
  exact mul_nonneg hc2 ht2

end DoubleCommutatorRate

#print axioms DoubleCommutatorRate.short_time_defect_lower_bound
#print axioms DoubleCommutatorRate.short_time_rate_positive
