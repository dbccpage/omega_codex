import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.SplitPrimes.CyclotomicUnramified

open Polynomial

namespace MumfordTateTateForms

theorem schur_exists_large_prime_dvd_eval (f : ℤ[X]) (hf : 0 < f.natDegree) (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n := by
  set c := f.eval 0 with hc
  by_cases hc0 : c = 0
  · obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (M + 1)
    refine ⟨p, hp, by omega, p, ?_⟩
    have h := sub_dvd_eval_sub (p : ℤ) 0 f
    rw [← hc, hc0, sub_zero, sub_zero] at h
    exact h
  set Q : ℤ := (M.factorial : ℤ) with hQ
  have hQ0 : Q ≠ 0 := by
    rw [hQ]
    exact_mod_cast Nat.factorial_ne_zero M
  have hfc : f - C c ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_zero, natDegree_sub_C] at this
    omega
  have hfc' : f + C c ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_zero, natDegree_add_C] at this
    omega
  set g := (f - C c) * (f + C c) with hg
  have hg0 : g ≠ 0 := mul_ne_zero hfc hfc'
  have hinj : Function.Injective (fun t : ℤ => c * Q * t) := by
    intro s t hst
    exact mul_left_cancel₀ (mul_ne_zero hc0 hQ0) hst
  obtain ⟨a, ⟨t, rfl⟩, ha⟩ :=
    (Set.infinite_range_of_injective hinj).exists_notMem_finset g.roots.toFinset
  have hga : g.eval (c * Q * t) ≠ 0 := by
    intro h
    apply ha
    rw [Multiset.mem_toFinset, mem_roots hg0]
    exact h
  rw [hg, eval_mul, eval_sub, eval_add, eval_C] at hga
  have hdvd := sub_dvd_eval_sub (c * Q * t) 0 f
  rw [sub_zero, ← hc] at hdvd
  obtain ⟨e, he⟩ := hdvd
  set m := 1 + Q * t * e with hm
  have hfm : f.eval (c * Q * t) = c * m := by
    rw [hm]
    linear_combination he
  have hm1 : m.natAbs ≠ 1 := by
    intro h1
    rcases Int.natAbs_eq_iff.mp h1 with h | h
    · apply hga
      rw [hfm, h]
      push_cast
      ring
    · apply hga
      rw [hfm, h]
      push_cast
      ring
  obtain ⟨P, hP, hPm⟩ := Int.exists_prime_and_dvd hm1
  have hpn : Nat.Prime P.natAbs := Int.prime_iff_natAbs_prime.mp hP
  have h2 : (P.natAbs : ℤ) ∣ m := Int.natAbs_dvd.mpr hPm
  refine ⟨P.natAbs, hpn, ?_, c * Q * t, ?_⟩
  · by_contra hle
    push_neg at hle
    have h1 : (P.natAbs : ℤ) ∣ Q := by
      rw [hQ]
      exact_mod_cast Nat.dvd_factorial hpn.pos hle
    have h3 : (P.natAbs : ℤ) ∣ 1 := by
      have e1 : (1 : ℤ) = m - Q * (t * e) := by
        rw [hm]
        ring
      rw [e1]
      exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
    have h4 := Int.eq_one_of_dvd_one (by positivity) h3
    have := hpn.one_lt
    omega
  · rw [hfm]
    exact dvd_mul_of_dvd_right h2 c

theorem rat_polynomial_zsmul_eq_C_mul (b : ℤ) (q : ℚ[X]) : b • q = C (b : ℚ) * q := by
  ext n
  simp [coeff_smul, coeff_C_mul, zsmul_eq_mul]

theorem int_bezout_derivative_of_rat_bezout (f : ℤ[X]) (a c : ℚ[X])
    (h : a * f.map (algebraMap ℤ ℚ) + c * derivative (f.map (algebraMap ℤ ℚ)) = 1) :
    ∃ A B : ℤ[X], ∃ R : ℤ, R ≠ 0 ∧ A * f + B * derivative f = C R := by
  obtain ⟨b1, hb1, h1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨b2, hb2, h2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) c
  have hb1' : b1 ≠ 0 := nonZeroDivisors.ne_zero hb1
  have hb2' : b2 ≠ 0 := nonZeroDivisors.ne_zero hb2
  refine ⟨C b2 * IsLocalization.integerNormalization (nonZeroDivisors ℤ) a,
    C b1 * IsLocalization.integerNormalization (nonZeroDivisors ℤ) c, b1 * b2,
    mul_ne_zero hb1' hb2', ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, h1, h2, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
    ← derivative_map, rat_polynomial_zsmul_eq_C_mul, rat_polynomial_zsmul_eq_C_mul]
  simp only [eq_intCast, Int.cast_mul, C_mul]
  linear_combination (C (b1 : ℚ) * C (b2 : ℚ)) * h

theorem hensel_exists_padicInt_root {p : ℕ} [Fact p.Prime] (f : ℤ[X]) (n : ℤ) (h1 : (p : ℤ) ∣ f.eval n)
    (h2 : ¬ (p : ℤ) ∣ (derivative f).eval n) : ∃ z : ℤ_[p], aeval z f = 0 := by
  have e : ∀ q : ℤ[X], aeval (n : ℤ_[p]) q = ((q.eval n : ℤ) : ℤ_[p]) := by
    intro q
    rw [aeval_def, eval₂_at_intCast, Int.cast_id, eq_intCast]
  have hn1 : ‖aeval (n : ℤ_[p]) f‖ < 1 := by
    rw [e, PadicInt.norm_intCast_eq_padic_norm]
    exact Padic.norm_intCast_lt_one_iff.mpr h1
  have hn2 : ‖aeval (n : ℤ_[p]) (derivative f)‖ = 1 := by
    rw [e, PadicInt.norm_intCast_eq_padic_norm]
    exact le_antisymm (Padic.norm_int_le_one _)
      (not_lt.mp fun h => h2 (Padic.norm_intCast_lt_one_iff.mp h))
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := f) (a := (n : ℤ_[p])) (by rw [hn2, one_pow]; exact hn1)
  exact ⟨z, hz⟩

theorem exists_large_prime_padic_root_of_separable (g : ℚ[X]) (hsep : g.Separable) (hdeg : 0 < g.natDegree)
    (M : ℕ) : ∃ p : ℕ, ∃ _ : Fact p.Prime, M < p ∧ ∃ r : ℚ_[p], aeval r g = 0 := by
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  set f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g with hf
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbM
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hfg : f.map (algebraMap ℤ ℚ) = C (b : ℚ) * g := by
    rw [hb, rat_polynomial_zsmul_eq_C_mul]
  have hdegf : 0 < f.natDegree := by
    have := congrArg natDegree hfg
    rw [natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, natDegree_C_mul hbq] at this
    omega
  obtain ⟨a0, c0, hac⟩ := (hsep : IsCoprime g (derivative g))
  obtain ⟨A, B, R, hR0, hAB⟩ := int_bezout_derivative_of_rat_bezout f (C (b : ℚ)⁻¹ * a0) (C (b : ℚ)⁻¹ * c0) (by
    rw [hfg, derivative_C_mul]
    calc C (b : ℚ)⁻¹ * a0 * (C (b : ℚ) * g) + C (b : ℚ)⁻¹ * c0 * (C (b : ℚ) * derivative g)
        = C ((b : ℚ)⁻¹ * b) * (a0 * g + c0 * derivative g) := by rw [C_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hbq, C_1, one_mul, hac])
  obtain ⟨p, hp, hMp, n, hpn⟩ := schur_exists_large_prime_dvd_eval f hdegf (max M R.natAbs)
  haveI : Fact p.Prime := ⟨hp⟩
  have hpd : ¬ (p : ℤ) ∣ (derivative f).eval n := by
    intro hd
    have h := congrArg (eval n) hAB
    rw [eval_add, eval_mul, eval_mul, eval_C] at h
    have hR : (p : ℤ) ∣ R := h ▸ dvd_add (dvd_mul_of_dvd_right hpn _) (dvd_mul_of_dvd_right hd _)
    have hle := Int.natAbs_le_of_dvd_ne_zero hR hR0
    simp only [Int.natAbs_natCast] at hle
    have := le_max_right M R.natAbs
    omega
  obtain ⟨z, hz⟩ := hensel_exists_padicInt_root f n hpn hpd
  refine ⟨p, ⟨hp⟩, lt_of_le_of_lt (le_max_left _ _) hMp, algebraMap ℤ_[p] ℚ_[p] z, ?_⟩
  have h1 : aeval (algebraMap ℤ_[p] ℚ_[p] z) f = 0 := by
    rw [aeval_algebraMap_apply, hz, map_zero]
  rw [← aeval_map_algebraMap ℚ, hfg, map_mul, aeval_C] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd ((map_eq_zero _).mp h) hbq
  · exact h

end MumfordTateTateForms
