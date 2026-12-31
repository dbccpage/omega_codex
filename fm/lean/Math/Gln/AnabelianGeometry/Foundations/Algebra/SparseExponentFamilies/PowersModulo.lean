import Mathlib

namespace PadicSections
namespace G
namespace LevelCasts

def PowModPowSubOne (q n : ℕ) (x : ZMod n) : ZMod (q ^ n - 1) := (q : ZMod (q ^ n - 1)) ^ x.val

theorem natCast_pow_eq_one_zmod_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : (q : ZMod (q ^ n - 1)) ^ n = 1 := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
  have h2 : ((q ^ n : ℕ) : ZMod (q ^ n - 1)) = ((q ^ n - 1 : ℕ) : ZMod (q ^ n - 1)) + 1 := by
    rw [← Nat.cast_succ]; congr 1; omega
  rw [ZMod.natCast_self, zero_add] at h2
  rw [← h2]; push_cast; rfl

theorem pow_mod {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    (q : ZMod (q ^ n - 1)) ^ k = (q : ZMod (q ^ n - 1)) ^ (k % n) := by
  conv_lhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, natCast_pow_eq_one_zmod_pow_sub_one hq, one_pow, mul_one]

theorem QP_add_eq_mul {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (x y : ZMod n) :
    PowModPowSubOne q n (x + y) = PowModPowSubOne q n x * PowModPowSubOne q n y := by
  have : NeZero n := ⟨by omega⟩
  unfold PowModPowSubOne; rw [ZMod.val_add, ← pow_mod hq, pow_add]

theorem QP_natCast_eq_pow {q n : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    PowModPowSubOne q n (d : ZMod n) = (q : ZMod (q ^ n - 1)) ^ d := by
  unfold PowModPowSubOne; rw [ZMod.val_natCast, ← pow_mod hq]

theorem QP_zero_eq_one₂ (q n : ℕ) : PowModPowSubOne q n 0 = 1 := by
  unfold PowModPowSubOne; rw [ZMod.val_zero, pow_zero]

theorem QP_neg_mul_pow_eq_one {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    PowModPowSubOne q n (-(m : ZMod n)) * (q : ZMod (q ^ n - 1)) ^ m = 1 := by
  rw [← QP_natCast_eq_pow hq, ← QP_add_eq_mul hq hn, neg_add_cancel, QP_zero_eq_one₂]

theorem dvd_levels {q a b : ℕ} (hab : a ∣ b) : q ^ a - 1 ∣ q ^ b - 1 := by
  obtain ⟨c, rfl⟩ := hab
  simpa only [one_pow, pow_mul] using Nat.sub_dvd_pow_sub_pow (q ^ a) 1 c

theorem cast_natCast_pow {q a b : ℕ} (hab : a ∣ b) (k : ℕ) :
    (ZMod.cast ((q : ZMod (q ^ b - 1)) ^ k) : ZMod (q ^ a - 1)) = (q : ZMod (q ^ a - 1)) ^ k := by
  rw [ZMod.cast_pow (dvd_levels hab), ZMod.cast_natCast (dvd_levels hab)]

theorem cast_QP_of_dvd {q a b : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b) (hab : a ∣ b) (x : ZMod b) :
    (ZMod.cast (PowModPowSubOne q b x) : ZMod (q ^ a - 1)) = PowModPowSubOne q a (ZMod.cast x) := by
  have : NeZero b := ⟨by omega⟩
  unfold PowModPowSubOne
  rw [cast_natCast_pow hab, ZMod.cast_eq_val x, ZMod.val_natCast, ← pow_mod hq]

theorem cast_neg_natCast {a b : ℕ} (hab : a ∣ b) (m : ℕ) :
    (ZMod.cast (-(m : ZMod b)) : ZMod a) = -(m : ZMod a) := by
  rw [ZMod.cast_neg hab, ZMod.cast_natCast hab]

theorem cast_mul_levels {q a b : ℕ} (hab : a ∣ b) (x y : ZMod (q ^ b - 1)) :
    (ZMod.cast (x * y) : ZMod (q ^ a - 1)) = ZMod.cast x * ZMod.cast y := by
  exact ZMod.cast_mul (dvd_levels hab) x y

end LevelCasts
end G
end PadicSections
