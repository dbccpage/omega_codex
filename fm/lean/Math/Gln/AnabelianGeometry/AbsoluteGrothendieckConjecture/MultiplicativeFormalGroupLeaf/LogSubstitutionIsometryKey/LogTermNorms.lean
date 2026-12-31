import Mathlib

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

noncomputable section

def levelRadius (p n : ℕ) : ℝ := (p : ℝ) ^ (-(1 : ℝ) / ((p ^ (n + 1) : ℕ) : ℝ))

def contractionBound (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ))

theorem norm_natCast_eq_one_of_not_prime_dvd {K : Type*} [NormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) (hpK : ‖(p : K)‖ < 1) {c : ℕ} (hc : ¬ p ∣ c) : ‖(c : K)‖ = 1 := by
  have hcop : Nat.Coprime p c := (Nat.Prime.coprime_iff_not_dvd hp).2 hc
  have h1 : (1 : ℤ) = (p : ℤ) * Nat.gcdA p c + (c : ℤ) * Nat.gcdB p c := by
    have := Nat.gcd_eq_gcd_ab p c
    simpa [Nat.Coprime.gcd_eq_one hcop] using this
  have h1K : (1 : K) = (p : K) * ((Nat.gcdA p c : ℤ) : K) + (c : K) * ((Nat.gcdB p c : ℤ) : K) := by
    have := congrArg (fun z : ℤ => (z : K)) h1
    push_cast at this
    exact this
  have hle : ‖(c : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K c
  refine le_antisymm hle ?_
  have hA : ‖(p : K) * ((Nat.gcdA p c : ℤ) : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(p : K)‖ * ‖((Nat.gcdA p c : ℤ) : K)‖ ≤ ‖(p : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _)
      _ < 1 := by simpa using hpK
  have hB : ‖(c : K) * ((Nat.gcdB p c : ℤ) : K)‖ ≤ ‖(c : K)‖ := by
    rw [norm_mul]
    calc ‖(c : K)‖ * ‖((Nat.gcdB p c : ℤ) : K)‖ ≤ ‖(c : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _)
      _ = ‖(c : K)‖ := mul_one _
  have hmax := IsUltrametricDist.norm_add_le_max ((p : K) * ((Nat.gcdA p c : ℤ) : K))
    ((c : K) * ((Nat.gcdB p c : ℤ) : K))
  rw [← h1K, norm_one] at hmax
  rcases le_max_iff.1 hmax with h | h
  · exact absurd h (not_le.2 hA)
  · exact h.trans hB

theorem add_two_le_pow_of_three_le {p : ℕ} (hp : 3 ≤ p) : ∀ m : ℕ, 1 ≤ m → m + 2 ≤ p ^ m
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simpa using hp
  | (m + 2), _ => by
      have ih := add_two_le_pow_of_three_le hp (m + 1) (by omega)
      rw [pow_succ]
      nlinarith

theorem pow_mul_add_pow_le_of_pow_mul_ne {p : ℕ} (hp : 3 ≤ p) (n v c : ℕ) (hc : 1 ≤ c)
    (hne : p ^ v * c ≠ p ^ (n + 1)) :
    p ^ (n + 1) * v + p ^ n ≤ p ^ (n + 1) * n + p ^ v * c := by
  have hQ1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
  rcases lt_trichotomy v n with h | h | h
  · rw [pow_succ]
    have h6 : 0 ≤ p ^ v * c := Nat.zero_le _
    generalize p ^ n = Q at hQ1 ⊢
    have h2 : Q * p * (v + 1) ≤ Q * p * n := Nat.mul_le_mul_left _ h
    have h5 : Q ≤ Q * p := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  · subst h
    have : p ^ v ≤ p ^ v * c := Nat.le_mul_of_pos_right _ hc
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, v = n + 1 + m := ⟨v - (n + 1), by omega⟩
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [add_zero] at hne ⊢
      have hc2 : 2 ≤ c := by
        rcases Nat.lt_or_ge c 2 with h' | h'
        · exfalso
          apply hne
          have : c = 1 := by omega
          subst this
          simp
        · exact h'
      rw [pow_succ]
      generalize p ^ n = Q at hQ1 ⊢
      have h3 : Q * p * 2 ≤ Q * p * c := Nat.mul_le_mul_left _ hc2
      have h5 : Q ≤ Q * p := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    · have hpm := add_two_le_pow_of_three_le hp m hm
      rw [show p ^ (n + 1 + m) = p ^ n * p * p ^ m by ring, show p ^ (n + 1) = p ^ n * p by ring]
      generalize p ^ n = Q at hQ1 ⊢
      generalize p ^ m = M at hpm ⊢
      have h3 : Q * p * (m + 2) ≤ Q * p * M := Nat.mul_le_mul_left _ hpm
      have h4 : Q * p * M ≤ Q * p * M * c := Nat.le_mul_of_pos_right _ hc
      have h5 : Q ≤ Q * p := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith

theorem scaledLogSeries_norm {K : Type*} [NormedField K] [IsUltrametricDist K] {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n k : ℕ) (hk : 1 ≤ k) (hkq : k ≠ p ^ (n + 1)) :
    ‖(p : K) ^ n / (k : K)‖ * levelRadius p n ^ k ≤ contractionBound p := by
  obtain ⟨v, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k) (by omega) p hp.one_lt.ne'
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hk
    · exact h
  have hnat := pow_mul_add_pow_le_of_pow_mul_ne hp3 n v c hc1 hkq
  have hlt : ‖(p : K)‖ < 1 := by
    rw [hpK]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hP1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  set P : ℝ := (p : ℝ) with hP
  set q : ℕ := p ^ (n + 1) with hqdef
  set Q : ℕ := p ^ n with hQdef
  have hqQ : (q : ℝ) = (Q : ℝ) * P := by simp [hqdef, hQdef, hP, pow_succ]
  have hQPositive : (0 : ℝ) < Q := by simp [hQdef]; exact pow_pos (by exact_mod_cast hp.pos) n
  have hqpos : (0 : ℝ) < q := by rw [hqQ]; positivity
  have hnorm : ‖(p : K) ^ n / (((p ^ v * c : ℕ)) : K)‖ = P ^ ((v : ℝ) - n) := by
    have : (((p ^ v * c : ℕ)) : K) = (p : K) ^ v * (c : K) := by push_cast; ring
    rw [this, norm_div, norm_mul, norm_pow, norm_pow, norm_natCast_eq_one_of_not_prime_dvd hp hlt hc, hpK, mul_one,
      Real.rpow_sub hP0, Real.rpow_natCast, Real.rpow_natCast, inv_pow, inv_pow]
    field_simp
  have hr : levelRadius p n ^ (p ^ v * c) = P ^ ((-(1 : ℝ) / q) * ((p ^ v * c : ℕ) : ℝ)) := by
    rw [levelRadius, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
  rw [hnorm, hr, ← Real.rpow_add hP0, contractionBound]
  apply Real.rpow_le_rpow_of_exponent_le hP1.le
  have hcast : (q : ℝ) * v + Q ≤ q * n + ((p ^ v * c : ℕ) : ℝ) := by exact_mod_cast hnat
  have hP' : (P : ℝ) ≠ 0 := hP0.ne'
  have key : -(1 : ℝ) / P - ((v : ℝ) - n + (-(1 : ℝ) / q) * ((p ^ v * c : ℕ) : ℝ))
      = ((q * n + ((p ^ v * c : ℕ) : ℝ)) - (q * v + Q)) / q := by
    rw [hqQ]
    field_simp
    ring
  have : 0 ≤ -(1 : ℝ) / P - ((v : ℝ) - n + (-(1 : ℝ) / q) * ((p ^ v * c : ℕ) : ℝ)) := by
    rw [key]; apply div_nonneg <;> linarith
  linarith

theorem scaledLogSeries_norm_q {K : Type*} [NormedField K] [IsUltrametricDist K] {p : ℕ} (hp : p.Prime)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    ‖(p : K) ^ n / ((p ^ (n + 1) : ℕ) : K)‖ * levelRadius p n ^ (p ^ (n + 1)) = 1 := by
  have hP0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : ((p ^ (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)
  have hr : levelRadius p n ^ (p ^ (n + 1)) = (p : ℝ)⁻¹ := by
    rw [levelRadius, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le, div_mul_cancel₀ _ hq0,
      Real.rpow_neg_one]
  rw [hr]
  push_cast
  rw [norm_div, norm_pow, norm_pow, hpK, pow_succ]
  have : (p : ℝ)⁻¹ ≠ 0 := by positivity
  field_simp

theorem contractionBound_lt_one {p : ℕ} (hp : p.Prime) : contractionBound p < 1 := by
  have hP1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply Real.rpow_lt_one_of_one_lt_of_neg hP1
  have : (0 : ℝ) < p := by linarith
  exact div_neg_of_neg_of_pos (by norm_num) this

theorem levelRadius_bounds {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ levelRadius p n ∧ levelRadius p n < 1 := by
  have hP1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq2 : (2 : ℝ) ≤ ((p ^ (n + 1) : ℕ) : ℝ) := by
    have : 2 ≤ p ^ (n + 1) :=
      le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    exact_mod_cast this
  have hqpos : (0 : ℝ) < ((p ^ (n + 1) : ℕ) : ℝ) := by linarith
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hP1.le
    rw [neg_div, neg_le_neg_iff]
    rw [div_le_div_iff₀ hqpos (by norm_num)]
    linarith
  · exact Real.rpow_lt_one_of_one_lt_of_neg hP1 (div_neg_of_neg_of_pos (by norm_num) hqpos)

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
