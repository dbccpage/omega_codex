import Gln.ForMathlib.NumberTheory.Nagell.IdealSums

open NumberField Module Finset ArithmeticFunction

namespace Science.Nagell

open Science.HeckeCharacters (idealsUpTo)

variable {K : Type*} [Field K] [NumberField K]

private theorem exists_absNorm_eq_pow {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    ∃ p n : ℕ, 0 < n ∧ (p : 𝓞 K) ∈ P ∧ p.Prime ∧ Ideal.absNorm P = p ^ n := by
  have := hP.isMaximal h0
  exact Ideal.exists_prime_and_absNorm_eq_pow P

open scoped Classical in
theorem card_prime_absNorm_eq_le (x : ℝ) (m : ℕ) :
    ((idealsUpTo K x).filter fun P => P.IsPrime ∧ Ideal.absNorm P = m).card ≤ finrank ℚ K := by
  set S := (idealsUpTo K x).filter fun P => P.IsPrime ∧ Ideal.absNorm P = m with hS
  rcases S.eq_empty_or_nonempty with h | ⟨P₀, hP₀⟩
  · simp [h]
  have mem : ∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P = m := fun P hP => by
    have := mem_filter.1 hP
    exact ⟨(mem_idealsUpTo_iff.1 this.1).1, this.2⟩
  obtain ⟨p, n, hn, -, hp, e⟩ := exists_absNorm_eq_pow (mem _ hP₀).2.1 (mem _ hP₀).1
  have hm : m = p ^ n := (mem _ hP₀).2.2 ▸ e
  have hd : ∏ P ∈ S, P ∣ Ideal.span {(p : 𝓞 K)} := by
    refine Finset.prod_primes_dvd _ (fun P hP => Ideal.prime_of_isPrime (mem _ hP).1 (mem _ hP).2.1)
      (fun P hP => ?_)
    obtain ⟨q, k, hk, hq, hq', e'⟩ := exists_absNorm_eq_pow (mem _ hP).2.1 (mem _ hP).1
    have : q = p := by
      have h1 : q ∣ p ^ n := by rw [← hm, ← (mem _ hP).2.2, e']; exact dvd_pow_self _ hk.ne'
      exact (Nat.prime_dvd_prime_iff_eq hq' hp).1 (hq'.dvd_of_dvd_pow h1)
    rw [Ideal.dvd_span_singleton, ← this]
    exact hq
  have h2 := map_dvd Ideal.absNorm hd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    prod_congr rfl (fun P hP => (mem P hP).2.2), prod_const, hm,
    ← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
  nlinarith

private theorem log_absNorm_le {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    Real.log (Ideal.absNorm P) ≤ finrank ℚ K * vonMangoldt (Ideal.absNorm P) := by
  obtain ⟨p, n, hn, hmem, hp, e⟩ := exists_absNorm_eq_pow hP h0
  have h2 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.2 hmem)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, e, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
  rw [e, vonMangoldt_apply_pow hn.ne', vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  have : (n : ℝ) ≤ finrank ℚ K := by exact_mod_cast h2
  gcongr

open scoped Classical in
theorem sum_prime_log_mul_le (x : ℝ) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    ∑ P ∈ (idealsUpTo K x).filter (fun P => P.IsPrime), Real.log (Ideal.absNorm P) * g (Ideal.absNorm P) ≤
      (finrank ℚ K : ℝ) ^ 2 * ∑ m ∈ Icc 1 ⌊x⌋₊, vonMangoldt m * g m := by
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 ⌊x⌋₊) (g := fun P => Ideal.absNorm P), mul_sum]
  · refine sum_le_sum fun m _ => ?_
    rw [filter_filter]
    refine (sum_le_card_nsmul _ _ (finrank ℚ K * vonMangoldt m * g m) fun P hP => ?_).trans ?_
    · obtain ⟨h1, h2, rfl⟩ := mem_filter.1 hP
      exact mul_le_mul_of_nonneg_right (log_absNorm_le h2 (mem_idealsUpTo_iff.1 h1).1) (hg _)
    · have h1 : (((idealsUpTo K x).filter fun P => P.IsPrime ∧ Ideal.absNorm P = m).card : ℝ) ≤ finrank ℚ K := by
        exact_mod_cast card_prime_absNorm_eq_le x m
      have h2 : 0 ≤ (finrank ℚ K : ℝ) * vonMangoldt m * g m :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg) (hg _)
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right h1 h2).trans (le_of_eq (by ring))
  · intro P hP
    obtain ⟨h1, h2⟩ := mem_idealsUpTo_iff.1 (mem_filter.1 hP).1
    exact mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h => h1 (Ideal.absNorm_eq_zero_iff.1 h), Nat.le_floor h2⟩

end Science.Nagell
