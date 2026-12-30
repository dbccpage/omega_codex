import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.TriangularFamilyTrace
open PadicInt

theorem padicInt_eq_one_of_pow_prime_eq_one₄ {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (x : ℤ_[p]) (hx : (p : ℤ_[p]) ∣ x - 1)
    (h : x ^ p = 1) : x = 1 := by
  obtain ⟨y, hy⟩ := hx
  have hxy : x = 1 + p * y := by linear_combination hy
  obtain ⟨r, hr⟩ := hp.out.odd_of_ne_two h2
  have hg : (∑ i ∈ Finset.range p, x ^ i) * (x - 1) = x ^ p - 1 := geom_sum_mul x p
  rw [h, sub_self] at hg
  rcases mul_eq_zero.1 hg with h0 | h0
  · exfalso
    have hterm : ∀ i : ℕ, ∃ t : ℤ_[p], x ^ i = 1 + i * (p * y) + (p * y) ^ 2 * t := by
      intro i
      obtain ⟨t, ht⟩ := sq_dvd_add_pow_sub_sub ((p : ℤ_[p]) * y) (1 : ℤ_[p]) i
      refine ⟨t, ?_⟩
      rw [hxy]
      simp only [one_pow, one_mul] at ht
      linear_combination ht
    choose t ht using hterm
    have hsum : (∑ i ∈ Finset.range p, (i : ℕ)) = p * r := by
      have := Finset.sum_range_id_mul_two p
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
      rw [this, hr]; rw [Nat.add_sub_cancel]; ring
    have hsumQ : (∑ i ∈ Finset.range p, (i : ℤ_[p])) = (p : ℤ_[p]) * r := by
      rw [← Nat.cast_sum, hsum]; push_cast; ring
    have hS : (∑ i ∈ Finset.range p, x ^ i) =
        (p : ℤ_[p]) * (1 + p * (y * r + y ^ 2 * ∑ i ∈ Finset.range p, t i)) := by
      rw [Finset.sum_congr rfl fun i _ => ht i]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsumQ]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [hS] at h0
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have h1 := (mul_eq_zero.1 h0).resolve_left hp0
    have := congrArg (PadicInt.toZMod (p := p)) h1
    rw [map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, map_zero] at this
    exact one_ne_zero this
  · exact sub_eq_zero.1 h0

theorem padicInt_eq_one_of_pow_eq_one {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) :
    ∀ k : ℕ, 0 < k → ∀ x : ℤ_[p], (p : ℤ_[p]) ∣ x - 1 → x ^ k = 1 → x = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk x hx h
  by_cases hpk : p ∣ k
  · obtain ⟨k', rfl⟩ := hpk
    have hk' : 0 < k' := Nat.pos_of_mul_pos_left hk
    have hlt : k' < p * k' := lt_mul_left hk' hp.out.one_lt
    have hxp : (p : ℤ_[p]) ∣ x ^ p - 1 := dvd_trans hx (by simpa using sub_dvd_pow_sub_pow x 1 p)
    have := ih k' hlt hk' (x ^ p) hxp (by rw [← pow_mul]; exact h)
    exact padicInt_eq_one_of_pow_prime_eq_one₄ h2 x hx this
  · have hg : (∑ i ∈ Finset.range k, x ^ i) * (x - 1) = x ^ k - 1 := geom_sum_mul x k
    rw [h, sub_self] at hg
    rcases mul_eq_zero.1 hg with h0 | h0
    · exfalso
      have hz : PadicInt.toZMod x = 1 := by
        obtain ⟨y, hy⟩ := hx
        have : x = 1 + p * y := by linear_combination hy
        rw [this, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
      have := congrArg (PadicInt.toZMod (p := p)) h0
      rw [map_sum, map_zero] at this
      simp only [map_pow, hz, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
      exact hpk ((CharP.cast_eq_zero_iff (ZMod p) p k).1 this)
    · exact sub_eq_zero.1 h0

theorem padicInt_units_zpow_ne_one {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (u : ℤ_[p]ˣ) (hu : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1)
    (h1 : u ≠ 1) {n : ℤ} (hn : n ≠ 0) : u ^ n ≠ 1 := by
  intro h
  have h' : u ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with e | e
    · rw [e, zpow_natCast] at h; exact h
    · rw [e, zpow_neg, inv_eq_one, zpow_natCast] at h; exact h
  apply h1
  have := padicInt_eq_one_of_pow_eq_one h2 n.natAbs (Int.natAbs_pos.2 hn) (u : ℤ_[p]) hu
    (by rw [← Units.val_pow_eq_pow_val, h', Units.val_one])
  exact Units.ext this

end ArtinAllFieldsProofs.TriangularFamilyTrace
