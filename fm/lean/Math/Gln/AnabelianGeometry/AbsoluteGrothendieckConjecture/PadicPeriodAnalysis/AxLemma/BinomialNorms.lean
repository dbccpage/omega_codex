import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma

open Nat

theorem norm_natCast_eq_one_of_not_dvd {F : Type*} [NormedField F] [IsUltrametricDist F]
    {p : ℕ} (hp : p.Prime) (hpF : ‖(p : F)‖ = (p : ℝ)⁻¹) {c : ℕ} (hc : ¬ p ∣ c) :
    ‖(c : F)‖ = 1 := by
  apply le_antisymm (IsUltrametricDist.norm_natCast_le_one F c)
  by_contra hlt
  push Not at hlt
  have hcop : Nat.Coprime c p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hc)
  have hb := Nat.gcd_eq_gcd_ab c p
  rw [hcop.gcd_eq_one] at hb
  have h1 : (1 : F) = (c : F) * ((Nat.gcdA c p : ℤ) : F) + (p : F) * ((Nat.gcdB c p : ℤ) : F) := by
    have := congrArg (fun z : ℤ => (z : F)) hb
    push_cast at this
    exact this
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have ha : ‖(c : F) * ((Nat.gcdA c p : ℤ) : F)‖ < 1 := by
    rw [norm_mul]
    calc ‖(c : F)‖ * ‖((Nat.gcdA c p : ℤ) : F)‖ ≤ ‖(c : F)‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_intCast_le_one F _) (norm_nonneg _)
      _ < 1 := by simpa using hlt
  have hb' : ‖(p : F) * ((Nat.gcdB c p : ℤ) : F)‖ < 1 := by
    rw [norm_mul, hpF]
    calc (p : ℝ)⁻¹ * ‖((Nat.gcdB c p : ℤ) : F)‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_intCast_le_one F _) (by positivity)
      _ < 1 := by simpa using hp1
  have := IsUltrametricDist.norm_add_le_max ((c : F) * ((Nat.gcdA c p : ℤ) : F))
    ((p : F) * ((Nat.gcdB c p : ℤ) : F))
  rw [← h1, norm_one] at this
  exact absurd this (not_le.2 (max_lt ha hb'))

theorem mul_sub_one_mod_and_div {p t : ℕ} (hp : 0 < p) (ht : 0 < t) :
    (p * t - 1) % p = p - 1 ∧ (p * t - 1) / p = t - 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have e : p * (s + 1) - 1 = (p - 1) + p * s := by
    rw [Nat.mul_succ]
    generalize p * s = u
    omega
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega)]
    simp

theorem choose_prime_pow_sub_one_modEq_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.choose (p ^ (k + 1) - 1) (p ^ k - 1) ≡ 1 [MOD p] := by
  have := Fact.mk hp
  induction k with
  | zero => simp [Nat.ModEq.refl]
  | succ k ih =>
    have hp0 : 0 < p := hp.pos
    have h1 := mul_sub_one_mod_and_div hp0 (pow_pos hp0 (k + 1))
    have h2 := mul_sub_one_mod_and_div hp0 (pow_pos hp0 k)
    have e1 : p ^ (k + 1 + 1) = p * p ^ (k + 1) := by rw [pow_succ']
    have e2 : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
    have key := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := p ^ (k + 1 + 1) - 1) (k := p ^ (k + 1) - 1)
    rw [e1, h1.1, h1.2] at key
    conv at key => rhs; rw [e2, h2.1, h2.2]
    rw [Nat.choose_self, one_mul, ← e2] at key
    rw [e1]
    exact key.trans ih

theorem choose_prime_pow_succ_eq_mul_choose {p : ℕ} (hp : 0 < p) (k : ℕ) :
    Nat.choose (p ^ (k + 1)) (p ^ k) = p * Nat.choose (p ^ (k + 1) - 1) (p ^ k - 1) := by
  have hk : 0 < p ^ k := pow_pos hp k
  have hk1 : 0 < p ^ (k + 1) := pow_pos hp (k + 1)
  have := Nat.add_one_mul_choose_eq (p ^ (k + 1) - 1) (p ^ k - 1)
  rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hk] at this
  apply Nat.eq_of_mul_eq_mul_left hk
  rw [pow_succ] at this ⊢
  nlinarith [this]

theorem choose_prime_pow_mul_modEq {p : ℕ} (hp : p.Prime) (a m : ℕ) :
    Nat.choose (p ^ a * m) (p ^ a) ≡ m [MOD p] := by
  have := Fact.mk hp
  have := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := a) (a := m) (b := 1)
  simpa using this

theorem exists_norm_choose_eq_one_or_prime_pow {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F]
    {p : ℕ} (hp : p.Prime) (hpF : ‖(p : F)‖ = (p : ℝ)⁻¹) {n : ℕ} (hn : 2 ≤ n) :
    ∃ q, 1 ≤ q ∧ q < n ∧ (‖(Nat.choose n q : F)‖ = 1 ∨
      ∃ k, n = p ^ (k + 1) ∧ q = p ^ k ∧ ‖(Nat.choose n q : F)‖ = (p : ℝ)⁻¹) := by
  have hn0 : n ≠ 0 := by omega
  set a := n.factorization p
  set m := n / p ^ a
  have hnm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hnm; omega
  clear_value m
  by_cases hm1 : m = 1
  ·
    rw [hm1, mul_one] at hnm
    obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := by
      refine ⟨a - 1, ?_⟩
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h, pow_zero] at hnm; omega
      · omega
    refine ⟨p ^ k, Nat.one_le_iff_ne_zero.2 (pow_pos hp.pos k).ne', ?_, Or.inr ⟨k, ?_, rfl, ?_⟩⟩
    · rw [← hnm, hk]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)
    · rw [← hnm, hk]
    · rw [← hnm, hk, choose_prime_pow_succ_eq_mul_choose hp.pos k, Nat.cast_mul, norm_mul, hpF]
      have hnd : ¬ p ∣ Nat.choose (p ^ (k + 1) - 1) (p ^ k - 1) := by
        intro hd
        have := choose_prime_pow_sub_one_modEq_one hp k
        unfold Nat.ModEq at this
        rw [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt hp.one_lt] at this
        exact absurd this (by norm_num)
      rw [norm_natCast_eq_one_of_not_dvd hp hpF hnd, mul_one]
  · refine ⟨p ^ a, Nat.one_le_iff_ne_zero.2 hpa.ne', ?_, Or.inl ?_⟩
    · rw [← hnm]
      have : 2 ≤ m := by omega
      nlinarith
    · rw [← hnm]
      apply norm_natCast_eq_one_of_not_dvd hp hpF
      intro hd
      have := choose_prime_pow_mul_modEq hp a m
      apply hm
      exact (Nat.ModEq.dvd_iff this (dvd_refl p)).1 hd

end AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma
