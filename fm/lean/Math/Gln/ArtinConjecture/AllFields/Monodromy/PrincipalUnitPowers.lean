import Mathlib
namespace ArtinAllFields.OnePow
variable {p : ℕ} [hp : Fact p.Prime] {q : ℤ_[p]}

theorem nat_pow (odd : p ≠ 2) (hq : (p : ℤ_[p]) ∣ q) (n : ℕ) : ∃ y, (1 + q) ^ n = 1 + q * n * (1 + p * y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨m, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have h1 : ∀ k : ℕ, ∃ z, (1 + q) ^ k = 1 + q * (k + p * z) := fun k => by
    obtain ⟨r, rfl⟩ := hq
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih => obtain ⟨z, hz⟩ := ih; exact ⟨z + r * (k + p * z), by rw [pow_succ, hz]; push_cast; ring⟩
  obtain ⟨z, hz⟩ := h1 k
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq hp.out hq ((mul_dvd_mul (mul_dvd_mul_right hq q) hq).trans
    (pow_three' q ▸ pow_dvd_pow q (by have := hp.out.two_le; omega))) (k + p * z) m
  obtain ⟨i, hi⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 hk))).exists_right_inv
  refine ⟨i * (z + y), ?_⟩
  rw [pow_mul', hz, hy]
  push_cast
  linear_combination -(q * p ^ m * p * (z + y)) * hi

theorem exists_pow (odd : p ≠ 2) (hq : (p : ℤ_[p]) ∣ q) (h0 : q ≠ 0) : ∃ P : AddChar ℤ_[p] ℤ_[p], Continuous P ∧ Function.Injective P ∧
    (∀ n : ℕ, P n = (1 + q) ^ n) ∧ (∀ x, ∃ y, P x = 1 + q * x * (1 + p * y)) ∧ ∀ a, ∃ x, P x = 1 + q * a := by
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd q).2 hq)
  have hc := PadicInt.continuous_addChar_of_value_at_one (p := p) t
  have h1 := PadicInt.addChar_of_value_at_one_def (p := p) t
  generalize PadicInt.addChar_of_value_at_one (p := p) q t = P at hc h1
  have hn : ∀ n : ℕ, P n = (1 + q) ^ n := fun n => by rw [← h1, ← P.map_nsmul_eq_pow, nsmul_one]
  have key : ∀ x, ∃ y, P x = 1 + q * x * (1 + p * y) := fun x => by
    refine PadicInt.denseRange_natCast.induction_on x ?_ fun n => hn n ▸ nat_pow odd hq n
    have : IsClosed {z : ℤ_[p] × ℤ_[p] | P z.1 = 1 + q * z.1 * (1 + p * z.2)} := isClosed_eq (by fun_prop) (by fun_prop)
    simpa [Set.image] using (this.isCompact.image continuous_fst).isClosed
  refine ⟨P, hc, fun a b e => ?_, hn, key, fun a => ?_⟩
  · obtain ⟨y, hy⟩ := key (a - b)
    have hx : P (a - b) = 1 := by rw [sub_eq_add_neg, P.map_add_eq_mul, e, ← P.map_add_eq_mul]; simp
    have : 1 + p * y ≠ 0 := fun h => PadicInt.prime_p.not_dvd_one ⟨-y, by linear_combination h⟩
    simpa [hx, h0, this, sub_eq_zero] using hy
  · obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (f := fun x => ‖1 + q * a - P x‖) (by fun_prop)
    obtain ⟨d, hd⟩ : ∃ d, P x = 1 + q * a - q * d := (key x).elim fun y hy => ⟨a - x * (1 + p * y), by rw [hy]; ring⟩
    obtain ⟨z, hz⟩ : ∃ z, 1 + q * a - P (x + d) = (1 + q * a - P x) * (p * z) := by
      obtain ⟨y, hy⟩ := key d
      obtain ⟨r, rfl⟩ := hq
      exact ⟨-y - r * (a - d) * (1 + p * y), by rw [P.map_add_eq_mul, hd, hy]; ring⟩
    have h2 : ‖1 + q * a - P x‖ ≤ ‖1 + q * a - P (x + d)‖ := hx (Set.mem_univ _)
    have h3 := (PadicInt.norm_lt_one_iff_dvd (p := p) (p * z)).2 (dvd_mul_right _ _)
    rw [hz, norm_mul] at h2
    exact ⟨x, (sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith))).symm⟩
end ArtinAllFields.OnePow
