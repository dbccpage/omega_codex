import Mathlib

namespace GeneralLinearForms.Proofs₂.DirichletConvolutionBound

lemma loc (x y : ℝ) (hy : 1 < y) (hxy : y ≤ x) (e : ℕ) :
    (e + 1 : ℝ) ≤ (1 + 1 / (y - 1)) * x ^ e := by
  have h0 : 0 < y - 1 := by linarith
  have h1 : 1 + (e : ℝ) * (y - 1) ≤ y ^ e := by
    have := one_add_mul_le_pow (a := y - 1) (by linarith) e
    simpa using this
  have h2 : y ^ e ≤ x ^ e := pow_le_pow_left₀ (by linarith) hxy e
  have h3 : (e + 1 : ℝ) ≤ (1 + 1 / (y - 1)) * (1 + (e : ℝ) * (y - 1)) := by
    have : (1 + 1 / (y - 1)) * (1 + (e : ℝ) * (y - 1)) = 1 + e * (y - 1) + 1 / (y - 1) + e := by
      field_simp
      ring
    rw [this]
    have := div_pos one_pos h0
    have : 0 ≤ (e : ℝ) * (y - 1) := by positivity
    linarith
  have hK : 0 ≤ 1 + 1 / (y - 1) := by positivity
  exact h3.trans (mul_le_mul_of_nonneg_left (h1.trans h2) hK)

lemma loc2 (x : ℝ) (hx : 2 ≤ x) (e : ℕ) : (e + 1 : ℝ) ≤ x ^ e := by
  have := one_add_mul_le_pow (a := x - 1) (by linarith) e
  have h : (e : ℝ) * 1 ≤ e * (x - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  simp only [add_sub_cancel] at this
  linarith

theorem div_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set y : ℝ := 2 ^ ε with hy
  have hy1 : 1 < y := Real.one_lt_rpow (by norm_num) hε
  set K : ℝ := 1 + 1 / (y - 1) with hK
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / (y - 1) := div_pos one_pos (by linarith)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / ε))
  refine ⟨K ^ N, by positivity, fun n hn => ?_⟩
  have e1 : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm]
  have e2 : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]; push_cast; rfl
  have e3 : ∏ p ∈ n.primeFactors, (if p < N then K else 1) ≤ K ^ N := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    refine pow_le_pow_right₀ hK1 ?_
    calc _ ≤ (Finset.range N).card := Finset.card_le_card fun p hp => by
            simpa using (Finset.mem_filter.1 hp).2
      _ = N := Finset.card_range N
  rw [e1, e2]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, ((if p < N then K else 1) * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        split_ifs with h
        · exact loc _ y hy1 (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _
        · rw [one_mul]
          refine loc2 _ ?_ _
          have h' : (2 : ℝ) ^ (1 / ε) ≤ p := hN.trans (by exact_mod_cast not_lt.1 h)
          calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
                rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
            _ ≤ _ := Real.rpow_le_rpow (by positivity) h' hε.le
    _ = (∏ p ∈ n.primeFactors, (if p < N then K else 1)) * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) :=
        Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right e3 (Finset.prod_nonneg fun _ _ => by positivity)

end GeneralLinearForms.Proofs₂.DirichletConvolutionBound
