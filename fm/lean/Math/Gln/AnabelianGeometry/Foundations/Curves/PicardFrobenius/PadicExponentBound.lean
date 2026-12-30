import Mathlib

namespace PadicSections
namespace G

theorem gcd_prime_pow_dvd_pow_valuation_pow_sub_one (r : ℕ) [Fact r.Prime] (b : ℤ_[r]) (M : ℕ) (hb : b ^ M ≠ 1) (q : ℕ)
    (hq : (r : ℤ) ∣ (q : ℤ) ^ M - 1) (c n : ℕ) (hc : 1 ≤ c)
    (hbn : PadicInt.toZModPow c b = ((q : ℕ) : ZMod (r ^ c)) ^ n) :
    Nat.gcd n (r ^ (c - 1)) ∣ r ^ (b ^ M - 1).valuation := by
  have hr := (Fact.out : r.Prime)
  obtain ⟨e, he, hge⟩ := (Nat.dvd_prime_pow hr).1 (Nat.gcd_dvd_right n (r ^ (c - 1)))
  have hen : r ^ e ∣ n := hge ▸ Nat.gcd_dvd_left n (r ^ (c - 1))
  have hec : e + 1 ≤ c := by omega
  have h1 : PadicInt.toZModPow (e + 1) b = ((q : ℕ) : ZMod (r ^ (e + 1))) ^ n := by
    rw [← PadicInt.cast_toZModPow (e + 1) c hec, hbn]
    rw [← ZMod.castHom_apply (h := pow_dvd_pow r hec) (R := ZMod (r ^ (e + 1))), map_pow, map_natCast]
  have h2 : ((q : ℕ) : ZMod (r ^ (e + 1))) ^ (M * r ^ e) = 1 := by
    have := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := r) (a := (q : ℤ) ^ M) (b := 1) hq e
    rw [one_pow] at this
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (r ^ (e + 1))).2 (by exact_mod_cast this)
    push_cast at h3
    rw [pow_mul]
    exact sub_eq_zero.1 h3
  have h4 : PadicInt.toZModPow (e + 1) (b ^ M - 1) = 0 := by
    rw [map_sub, map_pow, map_one, h1, ← pow_mul]
    obtain ⟨t, ht⟩ := hen
    rw [ht, show r ^ e * t * M = (M * r ^ e) * t by ring, pow_mul, h2, one_pow, sub_self]
  have h5 : b ^ M - 1 ∈ (Ideal.span {(r : ℤ_[r]) ^ (e + 1)} : Ideal ℤ_[r]) := by
    rw [← PadicInt.ker_toZModPow]; exact h4
  have h6 := (PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.2 hb) _).1 h5
  rw [hge]
  exact Nat.pow_dvd_pow r (by omega)

end G
end PadicSections
