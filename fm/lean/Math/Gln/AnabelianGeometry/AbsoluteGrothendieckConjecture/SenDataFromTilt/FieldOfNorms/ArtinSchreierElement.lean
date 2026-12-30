import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.StepPrimeToP

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_natCast_choose_prime_le_inv {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    ‖((p.choose k : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := hp.out.dvd_choose_self (Nat.pos_iff_ne_zero.1 hk0) hkp
  rw [hc, Nat.cast_mul, norm_mul, padicComplex_norm_prime₄]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)

theorem norm_sub_one_of_pow_prime_eq_one {ξ : ℂ_[p]} (hξ : ξ ^ p = 1) (hξ1 : ξ ≠ 1) :
    ‖ξ - 1‖ < 1 ∧ ‖(ξ - 1) ^ (p - 1) + p‖ ≤ (p : ℝ)⁻¹ * ‖ξ - 1‖ ∧
      ‖ξ - 1‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  set l := ξ - 1 with hl
  have hl0 : l ≠ 0 := sub_ne_zero.2 hξ1
  have hξn : ‖ξ‖ = 1 := normedField_norm_eq_one_of_pow_eq_one hp.out.pos hξ
  have hl1 : ‖l‖ ≤ 1 := by
    rw [hl, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hξn.le (by rw [norm_neg, norm_one]))
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hpc : ((q + 2 : ℕ) : ℂ_[p]) = (p : ℂ_[p]) := by rw [← hq]
  have hξq : ξ ^ (q + 2) = 1 := by rw [← hq]; exact hξ
  have ht := add_pow_eq_taylor_powTaylorRemainder (1 : ℂ_[p]) l q
  rw [show (1 : ℂ_[p]) + l = ξ by rw [hl]; ring, hξq, hpc] at ht
  set S0 : ℂ_[p] := ∑ j ∈ Finset.range q, l ^ j * ((q + 2).choose (j + 2) : ℂ_[p]) with hS0
  have htq : powTaylorRemainder 1 l q = S0 + l ^ q := by
    unfold powTaylorRemainder
    rw [Finset.sum_range_succ, hS0]
    simp only [one_pow, mul_one, Nat.sub_self, Nat.choose_self, Nat.cast_one]
  have key : l ^ (p - 1) + p = -(l * S0) := by
    rw [htq, one_pow, one_pow, mul_one] at ht
    have e : p - 1 = q + 1 := by omega
    rw [e]
    have h2 : l * ((p : ℂ_[p]) + l * (S0 + l ^ q)) = 0 := by linear_combination -ht
    have h3 : (p : ℂ_[p]) + l * (S0 + l ^ q) = 0 :=
      (mul_eq_zero.1 h2).resolve_left hl0
    linear_combination h3
  have hS0n : ‖S0‖ ≤ (p : ℝ)⁻¹ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp0.le (fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    rw [norm_mul, norm_pow]
    have hc : ‖(((q + 2).choose (j + 2) : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      rw [← hq]; exact norm_natCast_choose_prime_le_inv (k := j + 2) (by omega) (by omega)
    calc ‖l‖ ^ j * ‖(((q + 2).choose (j + 2) : ℕ) : ℂ_[p])‖ ≤ 1 * (p : ℝ)⁻¹ :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) hl1) hc (norm_nonneg _) zero_le_one
      _ = (p : ℝ)⁻¹ := one_mul _
  have hb : ‖l ^ (p - 1) + p‖ ≤ (p : ℝ)⁻¹ * ‖l‖ := by
    rw [key, norm_neg, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hS0n (norm_nonneg _)
  have hlt : ‖l‖ < 1 := by
    by_contra h
    have h1 : ‖l‖ = 1 := le_antisymm hl1 (not_lt.1 h)
    have e : l ^ (p - 1) = (l ^ (p - 1) + p) + -(p : ℂ_[p]) := by ring
    have h2 : ‖l ^ (p - 1)‖ ≤ (p : ℝ)⁻¹ := by
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hb.trans (by rw [h1, mul_one])
      · rw [norm_neg, padicComplex_norm_prime₄]
    rw [norm_pow, h1, one_pow] at h2
    linarith
  refine ⟨hlt, hb, ?_⟩
  have := norm_eq_of_norm_sub_le_mul_norm (u := l ^ (p - 1)) (a := -(p : ℂ_[p])) hlt
    (by rw [sub_neg_eq_add, norm_neg, padicComplex_norm_prime₄, mul_comm]; exact hb)
  rw [norm_pow, norm_neg, padicComplex_norm_prime₄] at this
  exact this

theorem artinSchreier_estimate {l : ℂ_[p]} (hl0 : l ≠ 0) (hlt : ‖l‖ < 1)
    (hb : ‖l ^ (p - 1) + p‖ ≤ (p : ℝ)⁻¹ * ‖l‖) (hL : ‖l‖ ^ (p - 1) = (p : ℝ)⁻¹) (w : ℂ_[p]) :
    ‖w ^ p - w - ((1 + l * w) ^ p - 1) / l ^ p‖ ≤ ‖l‖ * (max 1 ‖w‖) ^ (p - 1) ∧
      (max 1 ‖w‖) ^ p ≤ max 1 ‖((1 + l * w) ^ p - 1) / l ^ p‖ := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  set L := ‖l‖ with hLdef
  set T := max 1 ‖w‖ with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hwT : ‖w‖ ≤ T := le_max_right _ _
  have hL0 : 0 < L := norm_pos_iff.2 hl0
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
  set S1 : ℂ_[p] := ∑ j ∈ Finset.range q, (l * w) ^ j * ((q + 2).choose (j + 2) : ℂ_[p])
    with hS1
  have hpc : ((q + 2 : ℕ) : ℂ_[p]) = (p : ℂ_[p]) := by rw [← hq]
  have hpw : ∀ x : ℂ_[p], x ^ p = x ^ (q + 2) := fun x => congrArg (fun n => x ^ n) hq
  have ht := add_pow_eq_taylor_powTaylorRemainder (1 : ℂ_[p]) (l * w) q
  have htq : powTaylorRemainder 1 (l * w) q = S1 + (l * w) ^ q := by
    unfold powTaylorRemainder
    rw [Finset.sum_range_succ, hS1]
    simp only [one_pow, mul_one, Nat.sub_self, Nat.choose_self, Nat.cast_one]
  rw [htq, one_pow, one_pow, mul_one, hpc] at ht
  have hlq : l ^ q ≠ 0 := pow_ne_zero _ hl0
  have hlq1 : l ^ (q + 1) ≠ 0 := pow_ne_zero _ hl0
  have e1 : p - 1 = q + 1 := by omega
  rw [e1] at hb hL ⊢
  have key : w ^ p - w - ((1 + l * w) ^ p - 1) / l ^ p =
      -(((l ^ (q + 1) + p) / l ^ (q + 1)) * w + w ^ 2 * S1 / l ^ q) := by
    rw [hpw, hpw, hpw, ht]
    field_simp
    ring
  have hS1n : ‖S1‖ ≤ (p : ℝ)⁻¹ * T ^ (q - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    rw [norm_mul, norm_pow, norm_mul, mul_comm]
    have hc : ‖(((q + 2).choose (j + 2) : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      rw [← hq]; exact norm_natCast_choose_prime_le_inv (k := j + 2) (by omega) (by omega)
    have h2 : (L * ‖w‖) ^ j ≤ T ^ (q - 1) := by
      calc (L * ‖w‖) ^ j ≤ T ^ j := pow_le_pow_left₀ (by positivity)
            ((mul_le_of_le_one_left (norm_nonneg _) hlt.le).trans hwT) j
        _ ≤ T ^ (q - 1) := pow_le_pow_right₀ hT1 (by omega)
    exact mul_le_mul hc h2 (by positivity) hp0.le
  have hA : ‖(l ^ (q + 1) + p) / l ^ (q + 1) * w‖ ≤ L * T ^ (q + 1) := by
    rw [norm_mul, norm_div, norm_pow, hL]
    calc ‖l ^ (q + 1) + ↑p‖ / (p : ℝ)⁻¹ * ‖w‖ ≤ ((p : ℝ)⁻¹ * L) / (p : ℝ)⁻¹ * T :=
          mul_le_mul (div_le_div_of_nonneg_right hb hp0.le) hwT (norm_nonneg _) (by positivity)
      _ = L * T := by
          have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
          field_simp
      _ ≤ L * T ^ (q + 1) := mul_le_mul_of_nonneg_left (le_self_pow₀ hT1 (Nat.succ_ne_zero q)) hL0.le
  have hB : ‖w ^ 2 * S1 / l ^ q‖ ≤ L * T ^ (q + 1) := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · have : S1 = 0 := by rw [hS1, hq0, Finset.range_zero, Finset.sum_empty]
      rw [this, mul_zero, zero_div, norm_zero]; positivity
    rw [norm_div, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
    have hLq : (p : ℝ)⁻¹ = L ^ q * L := by rw [← hL, pow_succ]
    calc ‖w‖ ^ 2 * ‖S1‖ ≤ T ^ 2 * ((p : ℝ)⁻¹ * T ^ (q - 1)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwT 2) hS1n (norm_nonneg _) (by positivity)
      _ = L * T ^ (q + 1) * L ^ q := by
          rw [hLq]
          have : T ^ 2 * T ^ (q - 1) = T ^ (q + 1) := by rw [← pow_add]; congr 1; omega
          calc T ^ 2 * (L ^ q * L * T ^ (q - 1)) = L * (T ^ 2 * T ^ (q - 1)) * L ^ q := by ring
            _ = _ := by rw [this]
  have hkey : ‖w ^ p - w - ((1 + l * w) ^ p - 1) / l ^ p‖ ≤ L * T ^ (q + 1) := by
    rw [key, norm_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA hB)
  refine ⟨hkey, ?_⟩
  by_cases hw1 : ‖w‖ ≤ 1
  · have : T = 1 := max_eq_left hw1
    rw [this, one_pow]; exact le_max_left _ _
  · push Not at hw1
    have hTw : T = ‖w‖ := max_eq_right hw1.le
    set c := ((1 + l * w) ^ p - 1) / l ^ p with hc
    have h1 : ‖w ^ p - c‖ < ‖w ^ p‖ := by
      have e : w ^ p - c = w + (w ^ p - w - c) := by ring
      rw [e, norm_pow]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · calc ‖w‖ = ‖w‖ ^ 1 := (pow_one _).symm
          _ < ‖w‖ ^ p := pow_lt_pow_right₀ hw1 (by omega)
      · calc ‖w ^ p - w - c‖ ≤ L * T ^ (q + 1) := hkey
          _ < 1 * ‖w‖ ^ (q + 1) := by rw [hTw]; exact mul_lt_mul_of_pos_right hlt (by positivity)
          _ < ‖w‖ ^ p := by rw [one_mul]; exact pow_lt_pow_right₀ hw1 (by omega)
    have h2 : ‖c‖ = ‖w ^ p‖ := by
      have := norm_eq_of_norm_sub_le_mul_norm (u := c) (a := w ^ p) (δ := ‖w ^ p - c‖ / ‖w ^ p‖)
        (by rw [div_lt_one (lt_of_le_of_lt (norm_nonneg _) h1)]; exact h1)
        (by rw [norm_sub_rev, div_mul_cancel₀ _ (ne_of_gt (lt_of_le_of_lt (norm_nonneg _) h1))])
      exact this
    rw [hTw, ← norm_pow, ← h2]
    exact le_max_right _ _

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
