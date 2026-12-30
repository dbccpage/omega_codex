import Mathlib


namespace ProPGrothendieck
variable {p : ℕ} [Fact p.Prime]

theorem eq_one_of_toZModPow_two_eq_one_of_pow_eq_one (N : ℕ) (hN : N ≠ 0) :
    ∀ u : ℤ_[p], PadicInt.toZModPow 2 u = 1 → u ^ N = 1 → u = 1 := by
  have hp : p.Prime := Fact.out
  have key : ∀ q : ℕ, q.Prime → ∀ u : ℤ_[p], PadicInt.toZModPow 2 u = 1 → u ^ q = 1 → u = 1 := by
    intro q hq u hu h
    by_contra hne
    have hs : ∑ i ∈ Finset.range q, u ^ i = 0 := by
      have := geom_sum_mul u q
      rw [h, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
    have := congrArg (PadicInt.toZModPow 2) hs
    simp only [map_sum, map_pow, hu, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_zero] at this
    rw [ZMod.natCast_eq_zero_iff, sq] at this
    exact hp.ne_one (Nat.isUnit_iff.1 (hq.prime.squarefree p this))
  induction N using induction_on_primes with
  | zero => exact absurd rfl hN
  | one => intro u _ h; simpa using h
  | prime_mul q m hq ih =>
    intro u hu h
    refine ih (fun h0 => hN (by simp [h0])) u hu (key q hq _ (by rw [map_pow, hu, one_pow]) ?_)
    rw [← pow_mul, mul_comm, h]

theorem prime_pow_dvd_sub_one_iff_toZModPow_eq_one {u : ℤ_[p]} {n : ℕ} : (p : ℤ_[p]) ^ n ∣ u - 1 ↔ PadicInt.toZModPow n u = 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

theorem eq_one_of_prime_sq_dvd_sub_one_of_pow_eq_one {u : ℤ_[p]} (h : (p : ℤ_[p]) ^ 2 ∣ u - 1) {N : ℕ} (n : N ≠ 0) (e : u ^ N = 1) : u = 1 := eq_one_of_toZModPow_two_eq_one_of_pow_eq_one N n u (prime_pow_dvd_sub_one_iff_toZModPow_eq_one.1 h) e

theorem prime_mul_pred_ne_zero : p * (p - 1) ≠ 0 := mul_ne_zero (Fact.out : p.Prime).ne_zero (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)

theorem prime_sq_dvd_pow_prime_sub_one {u : ℤ_[p]} (h : (p : ℤ_[p]) ∣ u - 1) : (p : ℤ_[p]) ^ 2 ∣ u ^ p - 1 := by simpa using dvd_sub_pow_of_dvd_sub h 1

theorem prime_sq_dvd_unit_pow_prime_mul_pred_sub_one {u : ℤ_[p]} (h : IsUnit u) : (p : ℤ_[p]) ^ 2 ∣ u ^ (p * (p - 1)) - 1 := by
  rw [pow_mul']
  refine prime_sq_dvd_pow_prime_sub_one ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, map_pow, ZMod.pow_card_sub_one_eq_one (h.map _).ne_zero, sub_self]

theorem isOfFinOrder_padicUnit_iff_pow_prime_mul_pred_eq_one (u : ℤ_[p]ˣ) : IsOfFinOrder u ↔ u ^ (p * (p - 1)) = 1 := by
  refine ⟨fun h => ?_, fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero prime_mul_pred_ne_zero, h⟩⟩
  obtain ⟨n, a, b⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact Units.ext (eq_one_of_prime_sq_dvd_sub_one_of_pow_eq_one (Units.val_pow_eq_pow_val u _ ▸ prime_sq_dvd_unit_pow_prime_mul_pred_sub_one u.isUnit) a.ne' (by rw [← Units.val_pow_eq_pow_val, pow_right_comm, b, one_pow]; rfl))

end ProPGrothendieck
