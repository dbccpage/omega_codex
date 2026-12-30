import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.O
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments.W
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ValuationPowerSum (k : ℕ) : ℕ := ∑ b ∈ Finset.range k, p ^ padicValNat p (b + 1)

theorem o4_v0 {m t : ℕ} (ht : t + 1 < p) : padicValNat p (p * m + t + 1) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  rw [add_assoc, Nat.dvd_add_right (dvd_mul_right p m)]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos t) ht

theorem Sn_prime_mul (m : ℕ) : ValuationPowerSum p (p * m) = (p - 1) * m + p * ValuationPowerSum p m := by
  have hp := (Fact.out : p.Prime)
  induction m with
  | zero => simp [ValuationPowerSum]
  | succ m ih =>
    have hsplit : p * (m + 1) = p * m + ((p - 1) + 1) := by
      have := hp.one_le; rw [Nat.sub_add_cancel this]; ring
    rw [ValuationPowerSum, hsplit, Finset.sum_range_add, Finset.sum_range_succ, ← ValuationPowerSum, ih]
    have h1 : ∑ x ∈ Finset.range (p - 1), p ^ padicValNat p (p * m + x + 1) = p - 1 := by
      rw [Finset.sum_congr rfl (fun x hx => by
        rw [o4_v0 p (show x + 1 < p by rw [Finset.mem_range] at hx; omega), pow_zero])]
      simp
    have h2 : p ^ padicValNat p (p * m + (p - 1) + 1) = p * p ^ padicValNat p (m + 1) := by
      have e1 : p * m + (p - 1) + 1 = p * (m + 1) := by
        have := hp.one_le; rw [add_assoc, Nat.sub_add_cancel this]; ring
      rw [e1, padicValNat.mul hp.ne_zero (Nat.succ_ne_zero m), padicValNat.self hp.one_lt, pow_add,
        pow_one]
    have hS1 : ValuationPowerSum p (m + 1) = ValuationPowerSum p m + p ^ padicValNat p (m + 1) := by
      simp only [ValuationPowerSum]; rw [Finset.sum_range_succ]
    rw [h1, h2, hS1]
    ring

theorem Sn_prime_mul_add {m r : ℕ} (hr : r < p) : ValuationPowerSum p (p * m + r) = ValuationPowerSum p (p * m) + r := by
  rw [ValuationPowerSum, Finset.sum_range_add, ← ValuationPowerSum]
  congr 1
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [o4_v0 p (show x + 1 < p by rw [Finset.mem_range] at hx; omega), pow_zero])]
  simp

theorem o4_main : ∀ e k : ℕ, k < p ^ e →
    ((e * (p - 1) + 1) * k + (e * (p - 1) + 1) : ℤ) ≤ p * ValuationPowerSum p k + p ^ e := by
  have hp := (Fact.out : p.Prime)
  intro e
  induction e with
  | zero =>
    intro k hk
    rw [pow_zero] at hk
    have : k = 0 := by omega
    subst this; simp [ValuationPowerSum]
  | succ e ih =>
    intro k hk
    set m := k / p
    set r := k % p
    have hk' : k = p * m + r := (Nat.div_add_mod k p).symm
    have hr : r < p := Nat.mod_lt k hp.pos
    have hm : m < p ^ e := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]; rw [pow_succ] at hk; exact hk
    have IH := ih m hm
    have hS : ValuationPowerSum p k = (p - 1) * m + p * ValuationPowerSum p m + r := by rw [hk', Sn_prime_mul_add p hr, Sn_prime_mul]
    rw [hS, hk']
    obtain ⟨P, hP⟩ : ∃ P, p = P + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
    have hrP : r ≤ P := by omega
    rw [hP] at IH ⊢
    simp only [Nat.add_sub_cancel]
    push_cast at IH ⊢
    have hrP' : (r : ℤ) ≤ P := by exact_mod_cast hrP
    have he : (0 : ℤ) ≤ e := by positivity
    have hP0 : (0 : ℤ) ≤ P := by positivity
    have hmul := mul_le_mul_of_nonneg_left IH (show (0 : ℤ) ≤ (P : ℤ) + 1 by positivity)
    have hx : (0 : ℤ) ≤ e * P * (P - r) := mul_nonneg (mul_nonneg he hP0) (by linarith)
    rw [pow_succ]
    nlinarith [hmul, hx]

theorem rho_sub_v {e v : ℕ} (hv : v < e) : rho p (e - v) = (p : ℝ) ^ v * rho p e := by
  have hp := (Fact.out : p.Prime)
  unfold rho
  rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  have e1 : (p : ℝ) ^ (e - 1) = (p : ℝ) ^ v * (p : ℝ) ^ (e - v - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [e1]
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ^ v ≠ 0 := pow_ne_zero _ (by linarith)
  have : (p : ℝ) ^ (e - v - 1) ≠ 0 := pow_ne_zero _ (by linarith)
  field_simp

theorem weight_eq_rho_mul_valuationPowerSum {e k : ℕ} (hk : k < p ^ e) : wk p e k = rho p e * (ValuationPowerSum p k : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have himg : Finset.Icc 1 k = (Finset.range k).image (· + 1) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨d - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [wk, ValuationPowerSum, Nat.cast_sum, Finset.mul_sum, himg,
    Finset.sum_image (fun a _ b _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  have hv : padicValNat p (b + 1) < e := by
    have h1 : p ^ padicValNat p (b + 1) ≤ b + 1 := Nat.le_of_dvd (Nat.succ_pos b) pow_padicValNat_dvd
    have h2 : p ^ padicValNat p (b + 1) < p ^ e := lt_of_le_of_lt h1 (by omega)
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 h2
  rw [rho_sub_v p hv, Nat.cast_pow]
  ring

theorem O4 : WeightLowerBound₂ p := by
  intro e k he hk
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hmain := o4_main p e k hk
  have hR : ((e * (p - 1) + 1) * k + (e * (p - 1) + 1) : ℝ) ≤ p * (ValuationPowerSum p k : ℝ) + (p : ℝ) ^ e := by
    exact_mod_cast hmain
  rw [weight_eq_rho_mul_valuationPowerSum p hk]
  have hrho : rho p e = (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e) := by
    unfold rho
    rw [Nat.totient_prime_pow hp (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
      Nat.cast_one]
    have e1 : (p : ℝ) ^ e = (p : ℝ) * (p : ℝ) ^ (e - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e1]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    have : (p : ℝ) ^ (e - 1) ≠ 0 := pow_ne_zero _ (by linarith)
    field_simp
  rw [hrho]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by linarith) _
  have hp0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hp0 hq)]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have key : ((e : ℝ) - 1 + p / ((p : ℝ) - 1)) * k / (p : ℝ) ^ e - 1 / ((p : ℝ) - 1) =
      (((e : ℝ) * ((p : ℝ) - 1) + 1) * k - (p : ℝ) ^ e) / (((p : ℝ) - 1) * (p : ℝ) ^ e) := by
    field_simp
    ring
  rw [key, div_mul_cancel₀ _ (mul_pos hp0 hq).ne']
  nlinarith [hR]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.O
