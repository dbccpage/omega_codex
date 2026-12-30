import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

namespace ProPGrothendieck.CurveTowers.U

private theorem step_pos (A B c h : ℚ) (h0 : 0 < h) (hB : h < B - A) : ∃ j : ℤ, A < c - j * h ∧ c - j * h < B := by
  refine ⟨⌈(c - A) / h⌉ - 1, ?_, ?_⟩
  · have := Int.ceil_lt_add_one ((c - A) / h)
    have h2 : ((⌈(c - A) / h⌉ : ℚ) - 1) * h < c - A := by
      rw [← lt_div_iff₀ h0]; linarith
    push_cast; linarith
  · have := Int.le_ceil ((c - A) / h)
    rw [div_le_iff₀ h0] at this
    push_cast; linarith

private theorem step_any (A B c h : ℚ) (h0 : h ≠ 0) (hB : |h| < B - A) : ∃ j : ℤ, A < c - j * h ∧ c - j * h < B := by
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · rw [abs_of_neg h1] at hB
    obtain ⟨j, a, b⟩ := step_pos A B c (-h) (by linarith) hB
    exact ⟨-j, by push_cast; linarith, by push_cast; linarith⟩
  · rw [abs_of_pos h1] at hB
    exact step_pos A B c h h1 hB

private theorem val_zero (l : ℕ) (hl : l.Prime) (n d : ℤ) (hn : ¬ (l : ℤ) ∣ n) (hd : ¬ (l : ℤ) ∣ d) :
    padicValRat l ((n : ℚ) / d) = 0 := by
  have := Fact.mk hl
  have n0 : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
    exact_mod_cast this
  have d0 : (d : ℚ) ≠ 0 := by
    have : d ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
    exact_mod_cast this
  rw [padicValRat.div n0 d0, padicValRat.of_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hn,
    padicValInt.eq_zero_of_not_dvd hd]
  simp

theorem arithmeticLemma_holds : V.ArithmeticLemma := by
  intro p N α δ s t hp hst hN hl hα
  obtain ⟨s', hs, hs't, hz⟩ : ∃ s', s ≤ s' ∧ s' < t ∧ ∀ ρ : ℚ, s' < ρ → ρ < t → ρ ≠ 0 := by
    by_cases h : 0 < t
    · exact ⟨max s 0, le_max_left _ _, max_lt hst h, fun ρ a _ => (lt_of_le_of_lt (le_max_right _ _) a).ne'⟩
    · exact ⟨s, le_rfl, hst, fun ρ _ b => (lt_of_lt_of_le b (not_lt.1 h)).ne⟩
  obtain ⟨M, hM0, hMc, hMd⟩ : ∃ M : ℕ, M ≠ 0 ∧ IsCoprime (α.num * δ.den) (M : ℤ) ∧
      ∀ l : ℕ, l.Prime → l ≠ p → l ∣ N → l ∣ M := by
    refine ⟨∏ l ∈ N.primeFactors.erase p, l, ?_, ?_, ?_⟩
    · exact Finset.prod_ne_zero_iff.2 fun l h => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h)).ne_zero
    · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
      refine Nat.Coprime.prod_right fun l h => ?_
      have h1 := Finset.mem_of_mem_erase h
      have h2 := Nat.prime_of_mem_primeFactors h1
      refine ((Nat.Prime.coprime_iff_not_dvd h2).2 fun h3 => ?_).symm
      refine hl l h2 (Finset.ne_of_mem_erase h) (Nat.dvd_of_mem_primeFactors h1) ?_
      rw [mul_right_comm]
      exact h3.mul_right _
    · intro l h1 h2 h3
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨h2, Nat.mem_primeFactors.2 ⟨h1, h3, hN⟩⟩)
  obtain ⟨u, v, huv⟩ := hMc
  have hNq : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hw : (0 : ℚ) < N * t - N * s' := by nlinarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|(M : ℚ) * α| / (N * t - N * s')) hp1
  have hpk : (0 : ℚ) < (p : ℚ) ^ k := by positivity
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
  obtain ⟨j, hj1, hj2⟩ := step_any (N * s') (N * t)
    (δ - ((u * (δ.num * α.den * p ^ k - 1) : ℤ) : ℚ) * α / p ^ k) (M * α / p ^ k)
    (div_ne_zero (mul_ne_zero hMq hα) hpk.ne') (by
      rw [abs_div, abs_of_pos hpk, div_lt_iff₀ hpk]
      rw [div_lt_iff₀ hw] at hk
      linarith)
  set a : ℤ := u * (δ.num * α.den * p ^ k - 1) + j * M with ha
  have e : δ - ((u * (δ.num * α.den * p ^ k - 1) : ℤ) : ℚ) * α / p ^ k - j * (M * α / p ^ k) = δ - a * α / p ^ k := by
    rw [ha]; push_cast; ring
  rw [e] at hj1 hj2
  have e1 : (N : ℚ) * ((δ - a * α / p ^ k) / N) = δ - a * α / p ^ k := by field_simp
  have l1 : s' < (δ - a * α / p ^ k) / N := by rw [lt_div_iff₀ hNq]; linarith
  have l2 : (δ - a * α / p ^ k) / N < t := by rw [div_lt_iff₀ hNq]; linarith
  refine ⟨a, k, _, lt_of_le_of_lt hs l1, l2, e1, hz _ l1 l2, fun l h1 h2 h3 => ?_⟩
  have e2 : δ - a * α / p ^ k = ((δ.num * α.den * p ^ k - a * (α.num * δ.den) : ℤ) : ℚ) / ((α.den * δ.den * p ^ k : ℤ) : ℚ) := by
    have d1 : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_nz
    have d2 : (δ.den : ℚ) ≠ 0 := by exact_mod_cast δ.den_nz
    push_cast
    rw [← Rat.mul_den_eq_num α, ← Rat.mul_den_eq_num δ]
    field_simp
  rw [e1, e2]
  refine val_zero l h1 _ _ (fun h => ?_) (fun h => ?_)
  · have e3 : δ.num * α.den * p ^ k - a * (α.num * δ.den) =
        1 + M * (v * (δ.num * α.den * p ^ k - 1) - j * (α.num * δ.den)) := by
      rw [ha]; linear_combination (-(δ.num * α.den * p ^ k - 1)) * huv
    rw [e3] at h
    have h4 : (l : ℤ) ∣ M := by exact_mod_cast hMd l h1 h2 h3
    have h5 := (dvd_add_left (h4.mul_right _)).1 h
    exact h1.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h5)
  · have h4 : l ∣ α.den * δ.den * p ^ k := by exact_mod_cast h
    rcases (Nat.Prime.dvd_mul h1).1 h4 with h5 | h5
    · exact hl l h1 h2 h3 (by rw [mul_assoc]; exact h5.mul_left _)
    · exact h2 ((Nat.prime_dvd_prime_iff_eq h1 hp).1 (h1.dvd_of_dvd_pow h5))

theorem exists_rat_padicValRat_two_mul_eq_zero : ∃ (a : ℤ) (k : ℕ) (ρ : ℚ), 0 < ρ ∧ ρ < 1 ∧ (2 : ℕ) * ρ = 1 - a * 1 / (3 : ℕ) ^ k ∧ ρ ≠ 0 ∧
    ∀ l : ℕ, l.Prime → l ≠ 3 → l ∣ 2 → padicValRat l ((2 : ℕ) * ρ) = 0 :=
  arithmeticLemma_holds 3 2 1 1 0 1 Nat.prime_three one_pos two_ne_zero (fun l h _ _ => by simpa using h.one_lt.ne') one_ne_zero

end ProPGrothendieck.CurveTowers.U
