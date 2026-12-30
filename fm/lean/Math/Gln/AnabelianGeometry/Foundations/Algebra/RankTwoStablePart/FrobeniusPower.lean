import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

theorem prime_dvd_neg_one_pow_prime_pow_add_one (p : ℕ) [hp : Fact p.Prime] (f : ℕ) : (p : ℤ) ∣ (-1 : ℤ) ^ (p ^ f) + 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_pow]
  ring

theorem prime_dvd_X_sub_C_pow_sub {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (f : ℕ) (r : R)
    (hr : r ^ (p ^ f) = r) :
    (p : R[X]) ∣ (X - C r) ^ (p ^ f) - (X ^ (p ^ f) - C r) := by
  obtain ⟨t, ht⟩ := exists_add_pow_prime_pow_eq hp.out (X : R[X]) (-C r) f
  obtain ⟨m, hm⟩ := prime_dvd_neg_one_pow_prime_pow_add_one p f
  have h1 : (-C r : R[X]) ^ (p ^ f) = C ((-1 : R) ^ (p ^ f)) * C r := by
    rw [neg_eq_neg_one_mul, mul_pow, ← C_pow, hr]; simp
  have h2 : ((-1 : R) ^ (p ^ f)) = (p : R) * (m : R) - 1 := by
    have := congrArg (fun z : ℤ => (z : R)) hm
    push_cast at this
    linear_combination this
  refine ⟨X * (-C r) * t + C (m : R) * C r, ?_⟩
  rw [sub_eq_add_neg (X : R[X]), ht, h1, h2]
  simp only [map_sub, map_mul, map_natCast, map_one]
  ring

theorem X_sub_C_pow_pow_eq_of_prime_pow_eq_zero {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (f : ℕ) (r : R)
    (hr : r ^ (p ^ f) = r) (m : ℕ) (hz : (p : R) ^ (m + 1) = 0) :
    ((X - C r) ^ (p ^ f)) ^ (p ^ m) = (X ^ (p ^ f) - C r) ^ (p ^ m) := by
  have h := dvd_sub_pow_of_dvd_sub (prime_dvd_X_sub_C_pow_sub p f r hr) m
  have hz' : ((p : R[X]) ^ (m + 1)) = 0 := by
    rw [← map_natCast (C : R →+* R[X]), ← C_pow, hz, C_0]
  rw [hz', zero_dvd_iff, sub_eq_zero] at h
  exact h

end Hzk
end G
end PadicSections
