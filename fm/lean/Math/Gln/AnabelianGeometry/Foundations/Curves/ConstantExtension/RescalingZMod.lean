import Mathlib

namespace PadicSections
namespace G

theorem natCast_pow_eq_one_zmod_pow_sub_one₂ (q n : ℕ) (hq : 1 ≤ q) : (q : ZMod (q ^ n - 1)) ^ n = 1 := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
  have h : ((q ^ n - 1 : ℕ) : ZMod (q ^ n - 1)) = 0 := ZMod.natCast_self _
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h
  exact h

theorem zmod_pow_eq_pow_of_mod_eq {M : ℕ} (x : ZMod M) (N a b : ℕ) (hx : x ^ N = 1) (hab : a % N = b % N) :
    x ^ a = x ^ b := by
  rw [← Nat.div_add_mod a N, ← Nat.div_add_mod b N, pow_add, pow_add, pow_mul, pow_mul, hx, one_pow,
    one_pow, hab]

theorem zmod_val_natCast_mul_mod (n f : ℕ) [NeZero n] (x : ZMod n) :
    ((f : ZMod n) * x).val % n = (f * x.val) % n := by
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mul_mod]

theorem pow_sub_one_dvd_pow_pow_sub_one (q f n : ℕ) : q ^ n - 1 ∣ (q ^ f) ^ n - 1 := by
  have h := Nat.sub_dvd_pow_sub_pow (q ^ n) 1 f
  rwa [one_pow, ← pow_mul, mul_comm, pow_mul] at h

theorem zmod_cast_cast_of_dvd {A B C : ℕ} [NeZero A] (hCB : C ∣ B) (x : ZMod A) :
    (ZMod.cast (ZMod.cast x : ZMod B) : ZMod C) = ZMod.cast x := by
  rw [ZMod.cast_eq_val x, ZMod.cast_eq_val x, ZMod.cast_natCast hCB]

end G
end PadicSections
