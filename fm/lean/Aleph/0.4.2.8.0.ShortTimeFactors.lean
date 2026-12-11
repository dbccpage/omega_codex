/-!
# Short-time arithmetic factors

Source: PO-000 Appendix B and the product-rule assembly `24 + 8 + 8 + 8 = 48`.
The factors `2 k g` and `4 k (k + 1) g²` specialise to `2g`, `4g`, `8g²`, and
`24g²`. When `24 g² t ≤ ν`, the quadratic lower expression factors as
`t * (ν - 24 g² t)`.

These are the integer coefficients. The operator-norm and support-expansion
arguments remain in the paper.

AuthorityEffect: None.

Terms: the support size `k`, the incident strength `g`, and the time step `t`
are supplied.
-/

namespace Aleph.ShortTimeFactors

def firstOrderFactor (k g : Nat) : Nat :=
  2 * k * g

def doubleCommutatorFactor (k g : Nat) : Nat :=
  4 * k * (k + 1) * g * g

theorem first_order_k1 (g : Nat) : firstOrderFactor 1 g = 2 * g := by
  simp [firstOrderFactor]

theorem first_order_k2 (g : Nat) : firstOrderFactor 2 g = 4 * g := by
  simp [firstOrderFactor, Nat.mul_assoc]

theorem double_factor_k1 (g : Nat) : doubleCommutatorFactor 1 g = 8 * g * g := by
  simp [doubleCommutatorFactor, Nat.mul_assoc]

theorem double_factor_k2 (g : Nat) : doubleCommutatorFactor 2 g = 24 * g * g := by
  simp [doubleCommutatorFactor, Nat.mul_assoc, Nat.mul_left_comm]

theorem product_rule_sum_eq_48 : 24 + 8 + 2 * 4 + 8 = 48 := by
  decide

theorem half_curvature : 48 / 2 = 24 := by
  decide

theorem quadratic_floor_factors (nu g t : Nat) (h : 24 * g * g * t ≤ nu) :
    nu * t - (24 * g * g * t) * t = (nu - 24 * g * g * t) * t := by
  have hsub := Nat.sub_mul nu (24 * g * g * t) t
  have hmul : 24 * g * g * t * t = (24 * g * g * t) * t := by
    simp [Nat.mul_assoc]
  omega

#print axioms double_factor_k2
#print axioms product_rule_sum_eq_48
#print axioms quadratic_floor_factors

end Aleph.ShortTimeFactors
