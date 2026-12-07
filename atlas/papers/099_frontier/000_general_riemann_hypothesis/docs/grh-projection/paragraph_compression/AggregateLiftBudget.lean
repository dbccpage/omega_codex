import Init

set_option autoImplicit false

/-!
The `S(n)` record for the product of lift heights keeps the total denominator
charge. Equal shares are one certificate of that total.

The equivalence is proved for `Int`, a linearly ordered commutative ring.
The two steps are cancellation of the common term `- m k A` and multiplication
by `ℓ > 0`. This file does not prove `heightLe_chainDeterminant_one_div`.
-/

namespace GRH.AggregateLiftBudget

def sumId : List Int → Int
  | [] => 0
  | b :: bs => b + sumId bs

/-- Sum of the verified bounds `k * (ℓ * B j - A)`. -/
def charge (k ℓ A : Int) : List Int → Int
  | [] => 0
  | b :: bs => k * (ℓ * b - A) + charge k ℓ A bs

theorem charge_total (k ℓ A : Int) (B : List Int) :
    charge k ℓ A B = k * (ℓ * sumId B) - (B.length : Int) * k * A := by
  induction B with
  | nil => simp [charge, sumId]
  | cons b bs ih =>
    simp only [charge, sumId, List.length_cons, ih]
    grind

/-- After the common direction term is removed, the height sum is one total charge. -/
theorem aggregate_lift_budget (k ℓ E A : Int) (B : List Int) (hℓ : 0 < ℓ) :
    charge k ℓ A B ≤ ℓ * E - (B.length : Int) * k * A ↔ k * sumId B ≤ E := by
  rw [charge_total, Int.sub_le_sub_right_iff]
  have hcomm : k * (ℓ * sumId B) = ℓ * (k * sumId B) := by grind
  rw [hcomm]
  constructor
  · exact fun h => Int.le_of_mul_le_mul_left h hℓ
  · exact fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hℓ)

/-- Charges `3` and `1`, with `k = 1` and `E = 4`, pay the error once.
The first charge is not the equal share `2`. -/
theorem unequal_shares_pay_once :
    charge 1 1 0 [3, 1] = 1 * 4 - (2 : Int) * 1 * 0 ∧
      1 * sumId [3, 1] = 4 ∧
      (3 : Int) ≠ 2 := by
  decide

/-! ## The square in one denominator term

`FitTwistsExist.sum_clearingBound_add_padicValNat_le` bounds one summand by
`C₀ f (m / k) b ℓ`. Fitting that term into `f a ℓ^3 / (m k)` with `a = x b`
is the equivalence below. One `m` is in the cost. The other is the split of
the budget across `m` lifts. `Data.m_mem` chooses `√x ≤ m ≤ 2√x`. That choice
is not a maximality theorem.
-/

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hc)] at hm
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hc), Rat.mul_one, ← Rat.div_def] at hm

theorem rat_mul_le_iff_right {a b c : Rat} (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b := by
  constructor
  · intro h
    exact Rat.le_of_mul_le_mul_right h hc
  · intro h
    exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)

theorem denominator_term_square (C0 f m k b ℓ x : Rat)
    (hf : 0 < f) (hm : 0 < m) (hk : 0 < k) (hb : 0 < b) (hℓ : 0 < ℓ) :
    C0 * f * (m / k) * b * ℓ ≤ f * x * b * ℓ ^ 3 / (m * k) ↔ C0 * m ^ 2 ≤ x * ℓ ^ 2 := by
  have hmk : 0 < m * k := Rat.mul_pos hm hk
  have hscale : 0 < f * b * ℓ := Rat.mul_pos (Rat.mul_pos hf hb) hℓ
  rw [rat_le_div_iff hmk]
  have hleft : C0 * f * (m / k) * b * ℓ * (m * k) = C0 * m ^ 2 * (f * b * ℓ) := by
    grind
  have hright : f * x * b * ℓ ^ 3 = x * ℓ ^ 2 * (f * b * ℓ) := by
    grind
  rw [hleft, hright]
  exact rat_mul_le_iff_right hscale

/-- The same total charge is one share `[4]` or the split `[3, 1]`.
The lengths differ, so `S(n)` here compares presentation cost of one demand.
It does not locate a zero. -/
theorem same_demand_different_presentation :
    charge 1 1 0 [4] = charge 1 1 0 [3, 1] ∧ charge 1 1 0 [4] = 4 ∧
      [4].length ≠ [3, 1].length := by
  decide

end GRH.AggregateLiftBudget

#print axioms GRH.AggregateLiftBudget.same_demand_different_presentation
