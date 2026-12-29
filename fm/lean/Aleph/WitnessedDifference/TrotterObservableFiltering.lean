import WitnessedDifference.LocalObservationCompletion

/-! Exact finite pairing, quotient-adapter and strict-margin theorems over cleared denominators.
    The analytic CAR product estimate and Lehmann positivity are written proofs;
    this module verifies their finite certificate consequences, not Python.
    Zero Classical.choice. -/
namespace WitnessedDifference.TrotterObservableFiltering

open WitnessedDifference.LocalObservationCompletion

def pairSum : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: xs => a - b + pairSum xs

theorem paired_bound (xs : List (Int × Int)) (h : Int)
    (bounds : ∀ p, p ∈ xs → iabs (p.1 - p.2) ≤ h) :
    iabs (pairSum xs) ≤ (xs.length : Int) * h := by
  induction xs with
  | nil =>
    simp [pairSum, iabs]
  | cons p xs ih =>
    have hp := bounds p (by simp)
    have hs := ih (fun q hq => bounds q (by simp [hq]))
    have ht := abs_triangle (p.1 - p.2) (pairSum xs)
    have hlen : ((p :: xs).length : Int) * h = (xs.length : Int) * h + h := by
      simp only [List.length_cons, Int.natCast_add, Int.add_mul]
      omega
    simp only [pairSum]
    rw [hlen]
    omega

theorem pair_normalization (pairs total average d : Int)
    (twice : total = 2 * pairs)
    (normalization : 2 * total * total * average = 2 * total * (pairs * d)) :
    2 * total * total * average = total * total * d := by
  rw [normalization, twice]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem square_bound (a b : Int) (hb : 0 ≤ b) (ha : iabs a ≤ b) : a * a ≤ b * b := by
  have bounds := (abs_le_iff a b).mp ha
  if h : 0 ≤ a then
    have h1 := Int.mul_le_mul_of_nonneg_right bounds.2 h
    have h2 := Int.mul_le_mul_of_nonneg_left bounds.2 hb
    exact Int.le_trans h1 h2
  else
    have hneg : 0 ≤ -a := by omega
    have hle : -a ≤ b := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right hle hneg
    have h2 := Int.mul_le_mul_of_nonneg_left hle hb
    have he : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [he] at h1
    exact Int.le_trans h1 h2

theorem energy_bound (lambda average bound : Int) (hl : 0 ≤ lambda)
    (hb : 0 ≤ bound) (ha : iabs average ≤ bound) :
    lambda * (average * average) ≤ lambda * (bound * bound) :=
  Int.mul_le_mul_of_nonneg_left (square_bound average bound hb ha) hl

theorem margin_positivity (approx limit err : Int)
    (error : iabs (approx - limit) ≤ err) (margin : err < limit) : 0 < approx := by
  have h := (abs_le_iff (approx - limit) err).mp error
  omega

theorem uniform_envelope_positive (approx limit numerator time : Int)
    (error : iabs (approx * time - limit * time) ≤ numerator)
    (strictThreshold : numerator < limit * time) : 0 < approx * time :=
  margin_positivity (approx * time) (limit * time) numerator error strictThreshold

theorem threshold_must_be_strict : (2 : Int) * 2 - 4 = 0 := by decide

theorem m1_value_cross_multiplication :
    (1 : Int) ^ 4 * 706440 = 4 * 21 * 841 * 10 := by decide

theorem staggered_difference (a : Int) : (-a) - a = -(2 * a) := by omega

theorem subdivision_square (x k : Int) : (k * x) * (k * x) = (k * k) * (x * x) := by
  simp only [Int.mul_comm, Int.mul_left_comm]

theorem quotient_adapter_iff {C R} (equiv : C → C → Prop) (adapter : C → R)
    (q : C → R) (hq : ∀ x y, q x = q y ↔ equiv x y) :
    (∀ x y, equiv x y → adapter x = adapter y) ↔
      ∀ x y, q x = q y → adapter x = adapter y := by
  constructor
  · exact fun h x y he => h x y ((hq x y).mp he)
  · exact fun h x y he => h x y ((hq x y).mpr he)

theorem kills_repairs_iff_translation_invariance {C R}
    (addC : C → C → C) (zeroC : C) (addR : R → R → R) (zeroR : R)
    (adapter : C → R) (repair : C → Prop)
    (unitC : ∀ b, addC zeroC b = b) (unitR : ∀ r, addR r zeroR = r)
    (linear : ∀ x y, adapter (addC x y) = addR (adapter x) (adapter y))
    (zero : adapter zeroC = zeroR) :
    (∀ b, repair b → adapter b = zeroR) ↔
      ∀ x b, repair b → adapter (addC x b) = adapter x := by
  constructor
  · intro h x b hb
    rw [linear, h b hb, unitR]
  · intro h b hb
    have he := h zeroC b hb
    rw [unitC, zero] at he
    exact he

theorem projector_adapter_kills_fixed_repairs (projector : Int → Int)
    (postprocess : Int → Int) (zero : postprocess 0 = 0)
    (b : Int) (fixed : projector b = b) : postprocess (b - projector b) = 0 := by
  rw [fixed, Int.sub_self, zero]

theorem exact_cochain_period (a b c d : Int) : (b - a) + (c - b) + (d - c) + (a - d) = 0 := by
  omega

theorem constant_is_not_exact : (1 : Int) + 1 + 1 + 1 ≠ 0 := by decide

end WitnessedDifference.TrotterObservableFiltering
