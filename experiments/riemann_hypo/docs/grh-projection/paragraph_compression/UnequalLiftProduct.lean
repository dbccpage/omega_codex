import Init

set_option autoImplicit false

/-!
Unequal shares of one error budget, on `Rat`.

`charge k ℓ A B` is the sum of the per-lift terms `k * (ℓ * B_j - A)`.
It equals `k * (ℓ * sum B) - (length B) * k * A`.
For `ℓ > 0`, that total is at most `ℓ * E - (length B) * k * A`
if and only if `k * sum B ≤ E`.
Equal shares are not a hypothesis. `[3, 1]` with `k = 1`, `ℓ = 1`, `A = 0`,
and `E = 4` meets the bound, and the first charge is not `E / 2`.

At `k * sum B = E` with `E = f * a * ℓ ^ 3`, the sum of the lift bounds
`d * k * (ℓ * B_j - A)` is `d * (f * a * ℓ ^ 4 - (length B) * k * A)`.
The scalar `b` is added after that sum. It is not a summand of `charge`.

Transporting this Rat identity onto `HeightLe` of `chainDeterminant` in
`LongForms.lean` (`heightLe_chainDeterminant_one_div`) is not proved here.
-/

namespace GRH.UnequalLiftProduct

def sumId (B : List Rat) : Rat := B.sum

/-- One lift's charge `k * (ℓ * B_j - A)`. -/
def perCharge (k ℓ A b : Rat) : Rat := k * (ℓ * b - A)

def charge (k ℓ A : Rat) (B : List Rat) : Rat :=
  (B.map (perCharge k ℓ A)).sum

/-- `d * k * (ℓ * B_j - A)`, the bound contributed by lift `j`. -/
def liftBound (d k ℓ A b : Rat) : Rat := d * perCharge k ℓ A b

def liftBoundSum (d k ℓ A : Rat) (B : List Rat) : Rat :=
  (B.map (liftBound d k ℓ A)).sum

/-- The scalar `b` is added to the lift-bound sum. It is not a lift charge. -/
def totalWithScalar (b d k ℓ A : Rat) (B : List Rat) : Rat :=
  d * b + liftBoundSum d k ℓ A B

def headCharge (k ℓ A : Rat) (B : List Rat) : Rat :=
  match B with
  | [] => 0
  | b :: _ => perCharge k ℓ A b

/-- Equal share of `E` across `m` lifts. Not assumed by `charge_total`. -/
def equalShare (E : Rat) (m : Nat) : Rat := E / (m : Rat)

def shares31 : List Rat := [3, 1]

def excessShares : List Rat := [5, 1]

theorem liftBound_expand (d k ℓ A b : Rat) :
    liftBound d k ℓ A b = d * k * (ℓ * b - A) := by
  unfold liftBound perCharge
  exact (Rat.mul_assoc d k (ℓ * b - A)).symm

theorem charge_total (k ℓ A : Rat) (B : List Rat) :
    charge k ℓ A B = k * (ℓ * sumId B) - (B.length : Rat) * k * A := by
  induction B with
  | nil =>
    simp [charge, sumId, List.map_nil, List.sum_nil, List.length_nil,
      Rat.zero_mul, Rat.mul_zero, Rat.sub_self]
  | cons b bs ih =>
    simp only [charge, sumId, perCharge, List.map_cons, List.sum_cons, List.length_cons,
      Rat.natCast_add] at ih ⊢
    rw [ih]
    grind

theorem sub_le_sub_right (a b c : Rat) : a - c ≤ b - c ↔ a ≤ b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_le_add_right]

/-- For `ℓ > 0`, the total charge stays within `ℓ * E` on the nose of the
common direction term if and only if `k * sum B ≤ E`. -/
theorem aggregate_lift_budget (k ℓ E A : Rat) (B : List Rat) (hℓ : 0 < ℓ) :
    charge k ℓ A B ≤ ℓ * E - (B.length : Rat) * k * A ↔ k * sumId B ≤ E := by
  rw [charge_total, sub_le_sub_right]
  have hcomm : k * (ℓ * sumId B) = ℓ * (k * sumId B) := by
    rw [← Rat.mul_assoc, Rat.mul_comm k ℓ, Rat.mul_assoc]
  rw [hcomm]
  constructor
  · intro h
    exact Rat.le_of_mul_le_mul_left h hℓ
  · intro h
    exact Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hℓ)

theorem charge_boundary (k ℓ E A : Rat) (B : List Rat) (h : k * sumId B = E) :
    charge k ℓ A B = ℓ * E - (B.length : Rat) * k * A := by
  rw [charge_total]
  have hcomm : k * (ℓ * sumId B) = ℓ * (k * sumId B) := by
    rw [← Rat.mul_assoc, Rat.mul_comm k ℓ, Rat.mul_assoc]
  rw [hcomm, h]

theorem liftBoundSum_eq_mul_charge (d k ℓ A : Rat) (B : List Rat) :
    liftBoundSum d k ℓ A B = d * charge k ℓ A B := by
  unfold liftBoundSum charge
  induction B with
  | nil =>
    simp [List.map_nil, List.sum_nil, Rat.mul_zero]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, liftBound, ih]
    rw [← Rat.mul_add]

theorem ell_mul_cube (ℓ f a : Rat) :
    ℓ * (f * a * ℓ ^ 3) = f * a * ℓ ^ 4 := by
  have hpow : ℓ ^ 3 * ℓ = ℓ ^ 4 := (Rat.pow_succ ℓ 3).symm
  rw [← Rat.mul_assoc, Rat.mul_comm ℓ (f * a), Rat.mul_assoc, Rat.mul_comm ℓ (ℓ ^ 3), hpow]

theorem boundary_sum_eq_fourth (d k ℓ f a A : Rat) (B : List Rat)
    (h : k * sumId B = f * a * ℓ ^ 3) :
    liftBoundSum d k ℓ A B =
      d * (f * a * ℓ ^ 4 - (B.length : Rat) * k * A) := by
  rw [liftBoundSum_eq_mul_charge, charge_boundary k ℓ (f * a * ℓ ^ 3) A B h]
  have hE : ℓ * (f * a * ℓ ^ 3) = f * a * ℓ ^ 4 := ell_mul_cube ℓ f a
  rw [hE]

theorem scalar_added_at_boundary (b d k ℓ f a A : Rat) (B : List Rat)
    (h : k * sumId B = f * a * ℓ ^ 3) :
    totalWithScalar b d k ℓ A B =
      d * (b + f * a * ℓ ^ 4 - (B.length : Rat) * k * A) := by
  unfold totalWithScalar
  rw [boundary_sum_eq_fourth d k ℓ f a A B h]
  grind

/-- Charges `3` and `1` pay `E = 4` once. The first charge is not the equal share. -/
theorem unequal_shares_pay_once :
    charge 1 1 0 shares31 = (1 : Rat) * 4 - (shares31.length : Rat) * 1 * 0 ∧
      headCharge 1 1 0 shares31 ≠ equalShare 4 shares31.length := by
  unfold charge headCharge equalShare shares31 perCharge
  with_unfolding_all decide

/-- A split past `E` fails the right-hand side of `aggregate_lift_budget`, hence the left. -/
theorem excess_split_fails :
    ¬ (charge (1 : Rat) 1 0 excessShares ≤
        (1 : Rat) * 4 - (excessShares.length : Rat) * 1 * 0) := by
  have hℓ : (0 : Rat) < 1 := by with_unfolding_all decide
  have hiff := aggregate_lift_budget 1 1 4 0 excessShares hℓ
  have hsum : ¬ (1 * sumId excessShares ≤ 4) := by
    unfold excessShares sumId
    with_unfolding_all decide
  intro hcharge
  exact hsum (hiff.mp hcharge)

/-- Fourth-power boundary for `[3, 1]` at `E = 4 * 1 * 1 ^ 3`. -/
theorem shares31_fourth_boundary :
    (1 : Rat) * sumId shares31 = (4 : Rat) * 1 * (1 : Rat) ^ 3 ∧
      liftBoundSum 1 1 1 0 shares31 =
        (1 : Rat) * ((4 : Rat) * 1 * (1 : Rat) ^ 4 - (shares31.length : Rat) * 1 * 0) := by
  have h : (1 : Rat) * sumId shares31 = (4 : Rat) * 1 * (1 : Rat) ^ 3 := by
    unfold sumId shares31
    with_unfolding_all decide
  exact ⟨h, boundary_sum_eq_fourth 1 1 1 4 1 0 shares31 h⟩

/-- On `[3, 1]`, scalar `b = 1` is outside the charge: the lift-bound sum equals
that charge, and the boundary total is the factored form with `b` added. -/
theorem scalar_not_inside_charge :
    totalWithScalar 1 1 1 1 0 shares31 =
      (1 : Rat) * (1 + (4 : Rat) * 1 * (1 : Rat) ^ 4 - (shares31.length : Rat) * 1 * 0) ∧
      liftBoundSum 1 1 1 0 shares31 = 4 ∧
      liftBoundSum 1 1 1 0 shares31 = charge 1 1 0 shares31 ∧
      totalWithScalar 1 1 1 1 0 shares31 ≠ charge 1 1 0 shares31 := by
  have hsum := shares31_fourth_boundary.1
  refine ⟨scalar_added_at_boundary 1 1 1 1 4 1 0 shares31 hsum, ?_, ?_, ?_⟩
  · unfold liftBoundSum liftBound perCharge shares31
    with_unfolding_all decide
  · unfold liftBoundSum liftBound charge perCharge shares31
    with_unfolding_all decide
  · unfold totalWithScalar liftBoundSum liftBound charge perCharge shares31
    with_unfolding_all decide

end GRH.UnequalLiftProduct

#print axioms GRH.UnequalLiftProduct.boundary_sum_eq_fourth
#print axioms GRH.UnequalLiftProduct.unequal_shares_pay_once
#print axioms GRH.UnequalLiftProduct.excess_split_fails
