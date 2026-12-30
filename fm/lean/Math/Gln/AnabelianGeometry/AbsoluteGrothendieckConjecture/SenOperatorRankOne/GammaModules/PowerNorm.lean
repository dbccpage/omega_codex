import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Statement

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

variable {p : ℕ} [Fact p.Prime]

theorem padicInt_norm_pow_sub_one_le (b : ℤ_[p]) (i : ℕ) : ‖b ^ i - 1‖ ≤ ‖b - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

theorem padicInt_norm_pow_sub_one_of_not_dvd (b : ℤ_[p]) (hb : ‖b - 1‖ < 1) (y : ℕ) (hy : ¬ p ∣ y) :
    ‖b ^ y - 1‖ = ‖b - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  have hy1 : ‖(y : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hy)
  have hd : ‖(∑ i ∈ Finset.range y, b ^ i) - y‖ < 1 := by
    have e : (∑ i ∈ Finset.range y, b ^ i) - y = ∑ i ∈ Finset.range y, (b ^ i - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun i _ => padicInt_norm_pow_sub_one_le b i) hb
  have hs : ‖∑ i ∈ Finset.range y, b ^ i‖ = 1 := by
    have : ∑ i ∈ Finset.range y, b ^ i = (y : ℤ_[p]) + ((∑ i ∈ Finset.range y, b ^ i) - y) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hy1]; exact hd.ne'), hy1]
    exact max_eq_left hd.le
  rw [hs, one_mul]

theorem binom_two (t : ℤ_[p]) (i : ℕ) : ‖(1 + t) ^ i - 1 - i * t‖ ≤ ‖t‖ ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (1 + t) ^ (i + 1) - 1 - ((i + 1 : ℕ) : ℤ_[p]) * t =
        (1 + t) * ((1 + t) ^ i - 1 - i * t) + (i : ℤ_[p]) * t ^ 2 := by push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

theorem padicInt_norm_pow_prime_sub_one (hp3 : 3 ≤ p) (a : ℤ_[p]) (ha : ‖a - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖a ^ p - 1‖ = (p : ℝ)⁻¹ * ‖a - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  congr 1
  set t := a - 1 with ht
  have hat : a = 1 + t := by rw [ht]; ring
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have e : (∑ i ∈ Finset.range p, a ^ i) - p =
      ∑ i ∈ Finset.range p, ((1 + t) ^ i - 1 - i * t) +
        t * (((∑ i ∈ Finset.range p, i : ℕ)) : ℤ_[p]) := by
    rw [hat, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have : (p : ℤ_[p]) = ∑ i ∈ Finset.range p, (1 : ℤ_[p]) := by simp
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsum : (∑ i ∈ Finset.range p, i : ℕ) = p * ((p - 1) / 2) := by
    rw [Finset.sum_range_id, Nat.mul_div_assoc]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have h2 : ‖t‖ ^ 2 ≤ ((p : ℝ) ^ 2)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hbound : ‖(∑ i ∈ Finset.range p, a ^ i) - p‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
        fun i _ => (binom_two t i).trans h2
    · rw [hsum, norm_mul, Nat.cast_mul, norm_mul, PadicInt.norm_p]
      calc ‖t‖ * ((p : ℝ)⁻¹ * ‖(((p - 1) / 2 : ℕ) : ℤ_[p])‖) ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * 1) :=
            mul_le_mul ha (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity))
              (by positivity) (by positivity)
        _ = ((p : ℝ) ^ 2)⁻¹ := by rw [mul_one, sq, mul_inv]
  have hlt : ((p : ℝ) ^ 2)⁻¹ < ‖(p : ℤ_[p])‖ := by
    rw [PadicInt.norm_p]
    apply inv_strictAnti₀ hp0
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    nlinarith
  have : ∑ i ∈ Finset.range p, a ^ i = (p : ℤ_[p]) + ((∑ i ∈ Finset.range p, a ^ i) - p) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (lt_of_le_of_lt hbound hlt).ne',
    max_eq_left (hbound.trans hlt.le), PadicInt.norm_p]

theorem norm_pow_prime_pow_sub_one (hp3 : 3 ≤ p) (a : ℤ_[p]) (ha : ‖a - 1‖ ≤ (p : ℝ)⁻¹) (v : ℕ) :
    ‖a ^ p ^ v - 1‖ = ‖((p : ℤ_[p]) ^ v)‖ * ‖a - 1‖ := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hle : ‖a ^ p ^ v - 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [ih]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ha
    rw [pow_succ, pow_mul, padicInt_norm_pow_prime_sub_one hp3 _ hle, ih, pow_succ, norm_mul, PadicInt.norm_p]
    ring

theorem normPowSubOneEq_holds : normPowSubOneEq := by
  intro p _ hp3 a ha x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  obtain ⟨v, y, hy, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' p (Fact.out : p.Prime).ne_one
  have hpv := norm_pow_prime_pow_sub_one hp3 a ha v
  have hlt : ‖a ^ p ^ v - 1‖ < 1 := by
    rw [hpv]
    have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    exact lt_of_le_of_lt ((mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ha) hp1
  have hy1 : ‖(y : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hy)
  rw [pow_mul, padicInt_norm_pow_sub_one_of_not_dvd _ hlt y hy, hpv, Nat.cast_mul, Nat.cast_pow, norm_mul, hy1, mul_one]

end AbsoluteGrothendieck.SenOperatorRankOne.A
