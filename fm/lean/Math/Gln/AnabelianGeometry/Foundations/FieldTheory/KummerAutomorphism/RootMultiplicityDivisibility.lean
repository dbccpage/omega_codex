import Mathlib

namespace PadicSections
namespace G
namespace RootMultiplicityPowDvd

open Polynomial

theorem rootMultiplicity_pow_eq_mul₂ {k : Type*} [Field k] (P : k[X]) (hP : P ≠ 0) (w : k) (d : ℕ) :
    (P ^ d).rootMultiplicity w = d * P.rootMultiplicity w := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) hP), ih]
    ring

theorem dvd_of_pow_eq {k : Type*} [Field k] (P Q : k[X]) (w : k) (hQ : Q.eval w ≠ 0)
    (hP : P ≠ 0) (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n (P.rootMultiplicity w)) (d : ℕ) (hd : 0 < d)
    (c : RatFunc k)
    (hc : c ^ n = (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) ^ d) :
    n ∣ d := by
  have hQ0 : Q ≠ 0 := fun h => hQ (by simp [h])
  set A := c.num
  set B := c.denom
  have hB : B ≠ 0 := c.denom_ne_zero
  have inj := IsFractionRing.injective k[X] (RatFunc k)
  have hBm : algebraMap k[X] (RatFunc k) B ≠ 0 := by
    rw [map_ne_zero_iff _ inj]; exact hB
  have hQm : algebraMap k[X] (RatFunc k) Q ≠ 0 := by
    rw [map_ne_zero_iff _ inj]; exact hQ0
  have hPm : algebraMap k[X] (RatFunc k) P ≠ 0 := by
    rw [map_ne_zero_iff _ inj]; exact hP
  have hA : A ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by
      rw [← RatFunc.num_div_denom c]
      show algebraMap k[X] (RatFunc k) A / _ = 0
      rw [h0, map_zero, zero_div]
    rw [hc0, zero_pow hn.ne'] at hc
    exact (pow_ne_zero d (div_ne_zero hPm hQm)) hc.symm
  rw [← RatFunc.num_div_denom c, div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hBm)
    (pow_ne_zero _ hQm), ← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul,
    ← map_mul] at hc
  have he := inj hc
  have hQr : Q.rootMultiplicity w = 0 := rootMultiplicity_eq_zero (by simpa [IsRoot] using hQ)
  have h1 := congrArg (fun F => F.rootMultiplicity w) he
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hQ0)),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hB)),
    rootMultiplicity_pow_eq_mul₂ _ hA, rootMultiplicity_pow_eq_mul₂ _ hQ0, rootMultiplicity_pow_eq_mul₂ _ hP, rootMultiplicity_pow_eq_mul₂ _ hB, hQr] at h1
  have h2 : n ∣ d * P.rootMultiplicity w := by
    have h3 : n ∣ d * P.rootMultiplicity w + n * B.rootMultiplicity w := by
      rw [← h1]; simp
    exact (Nat.dvd_add_left (dvd_mul_right n _)).mp h3
  exact hcop.dvd_of_dvd_mul_right h2

end RootMultiplicityPowDvd
end G
end PadicSections
