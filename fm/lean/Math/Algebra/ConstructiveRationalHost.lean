import Init.Grind
import WitnessedDifference.FiniteHermitianization

/-! Reuse Omega's constructive rational quotient as an inhabited ordered-field
host for the F2 analysis. This supplies standard algebra/order instances without
changing the existing rational definitions or identifying rationals with reals. -/
namespace WitnessedDifference.ConstructiveRationalHost
open Lean.Grind Std FiniteHermitianization

def npow (a : Q) : Nat → Q
  | 0 => 1
  | n+1 => npow a n * a

def zpow (a : Q) : Int → Q
  | .ofNat n => npow a n
  | .negSucc n => (npow a (n+1))⁻¹

theorem ofInt_add (a b : Int) : Q.ofInt (a+b)=Q.ofInt a+Q.ofInt b := by
  raw_law

theorem ofInt_neg (a : Int) : Q.ofInt (-a) = -Q.ofInt a := rfl

theorem zero_ne_one : (0:Q) ≠ 1 := by
  intro h
  have he := Quotient.exact h
  change (0:Int)*1=1*1 at he
  omega

theorem inv_ne_zero {a : Q} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro hi
  have hm := Q.mul_inv_cancel a ha
  rw [hi,Q.mul_zero] at hm
  exact zero_ne_one hm

theorem inv_inv (a : Q) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a=0
  · simp only [ha,Q.inv_zero]
  · calc
      (a⁻¹)⁻¹ = (a⁻¹)⁻¹ * 1 := (Q.mul_one _).symm
      _ = (a⁻¹)⁻¹ * (a⁻¹ * a) := by rw [Q.inv_mul_cancel a ha]
      _ = ((a⁻¹)⁻¹ * a⁻¹) * a := (Q.mul_assoc _ _ _).symm
      _ = a := by rw [Q.inv_mul_cancel (a⁻¹) (inv_ne_zero ha),Q.one_mul]

theorem zpow_neg (a : Q) (n : Int) : zpow a (-n) = (zpow a n)⁻¹ := by
  cases n with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => rfl
  | negSucc n => exact (inv_inv (npow a (n+1))).symm

instance field : Field Q where
  natCast := ⟨fun n => Q.ofInt (Int.ofNat n)⟩
  intCast := ⟨Q.ofInt⟩
  nsmul := ⟨fun n a => Q.ofInt (Int.ofNat n)*a⟩
  zsmul := ⟨fun n a => Q.ofInt n*a⟩
  npow := ⟨npow⟩
  zpow := ⟨zpow⟩
  add_assoc := Q.add_assoc
  add_comm := Q.add_comm
  add_zero := Q.add_zero
  neg_add_cancel := Q.neg_add_cancel
  mul_assoc := Q.mul_assoc
  mul_comm := Q.mul_comm
  mul_one := Q.mul_one
  one_mul := Q.one_mul
  left_distrib := Q.mul_add
  right_distrib := Q.add_mul
  zero_mul := Q.zero_mul
  mul_zero := Q.mul_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change Q.ofInt (Int.ofNat (n+1)) = Q.ofInt (Int.ofNat n)+Q.ofInt 1
    have he : Int.ofNat (n+1)=Int.ofNat n+1 := rfl
    rw [he]
    exact ofInt_add _ _
  sub_eq_add_neg := Q.sub_eq_add_neg
  intCast_neg := ofInt_neg
  neg_zsmul i a := by
    change Q.ofInt (-i)*a= -(Q.ofInt i*a)
    rw [ofInt_neg,Q.neg_mul]
  div_eq_mul_inv := Q.div_def
  zero_ne_one := zero_ne_one
  inv_zero := Q.inv_zero
  mul_inv_cancel := fun {a} ha => Q.mul_inv_cancel a ha
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg := zpow_neg

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind
  rename_i a
  change a.num*a.den ≤ a.num*a.den
  exact Int.le_refl _

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a=b := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  rename_i a b
  apply Quotient.sound
  exact Int.le_antisymm hab hba

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  rename_i a b
  exact Int.le_total (a.num*b.den) (b.num*a.den)

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  induction c using Quotient.ind
  rename_i a b c
  change a.num*b.den ≤ b.num*a.den at hab
  change b.num*c.den ≤ c.num*b.den at hbc
  change a.num*c.den ≤ c.num*a.den
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
  apply int_le_of_pos_mul_le b.den_pos
  calc
    b.den*(a.num*c.den) = (a.num*b.den)*c.den := by int_ring
    _ ≤ (b.num*a.den)*c.den := h1
    _ = (b.num*c.den)*a.den := by int_ring
    _ ≤ (c.num*b.den)*a.den := h2
    _ = b.den*(c.num*a.den) := by int_ring

instance linearOrder : IsLinearOrder Q where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  le_total := le_total

instance lawfulLT : LawfulOrderLT Q where
  lt_iff a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    rename_i a b
    change a.num*b.den < b.num*a.den ↔
      a.num*b.den ≤ b.num*a.den ∧ ¬ b.num*a.den ≤ a.num*b.den
    exact Int.lt_iff_le_and_not_ge

instance orderedAdd : OrderedAdd Q where
  add_le_left_iff {a b} c := by
    rw [Q.le_iff_sub_nonneg a b,Q.le_iff_sub_nonneg (a+c) (b+c)]
    have he : (b+c)-(a+c)=b-a := by rat_ring
    rw [he]

theorem lt_iff_sub_pos (a b : Q) : a < b ↔ 0 < b-a := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  rename_i a b
  change a.num*b.den < b.num*a.den ↔
    0*(b.den*a.den) < (b.num*a.den-a.num*b.den)*1
  simp only [Int.zero_mul,Int.mul_one]
  exact Int.sub_pos.symm

instance orderedRing : OrderedRing Q where
  zero_lt_one := by decide
  mul_lt_mul_of_pos_left {a b c} hab hc := by
    apply (lt_iff_sub_pos _ _).mpr
    rw [← Q.mul_sub]
    exact Q.mul_pos hc ((lt_iff_sub_pos _ _).mp hab)
  mul_lt_mul_of_pos_right {a b c} hab hc := by
    apply (lt_iff_sub_pos _ _).mpr
    rw [← Q.sub_mul]
    exact Q.mul_pos ((lt_iff_sub_pos _ _).mp hab) hc

/-- The host has decidable order inherited from the existing quotient. -/
instance decidableLE : DecidableLE Q := fun _a _b => inferInstance

end WitnessedDifference.ConstructiveRationalHost
