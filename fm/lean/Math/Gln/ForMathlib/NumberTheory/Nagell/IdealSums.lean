import Gln.ForMathlib.Complements
import Gln.ForMathlib.NumberTheory.HeckeCharacters.Defs

open NumberField Finset ArithmeticFunction UniqueFactorizationMonoid

namespace Science.Nagell

open Science.HeckeCharacters (idealsUpTo)

variable {K : Type*} [Field K] [NumberField K]

theorem mem_idealsUpTo_iff {x : ℝ} {I : Ideal (𝓞 K)} : I ∈ idealsUpTo K x ↔ I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ x := by
  refine (le_total 0 x).elim (HeckeCharacters.mem_idealsUpTo ·) fun hx => ?_
  have e : idealsUpTo K x = idealsUpTo K 0 := by simp [idealsUpTo, Nat.floor_of_nonpos hx]
  rw [e, HeckeCharacters.mem_idealsUpTo le_rfl]
  refine and_congr_right fun h => iff_of_false ?_ fun k => ?_
  · simpa [Ideal.absNorm_eq_zero_iff] using h
  · exact h (by simpa [Ideal.absNorm_eq_zero_iff] using k.trans hx)

theorem absNorm_pos {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : (0 : ℝ) < Ideal.absNorm I := by
  have : Ideal.absNorm I ≠ 0 := fun e => h (Ideal.absNorm_eq_zero_iff.1 e)
  positivity

open scoped Classical in
theorem sum_dvd_eq (W : ℝ → ℝ) {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) (x : ℝ) :
    ∑ I ∈ idealsUpTo K x, (if D ∣ I then W (Ideal.absNorm I / x) else 0) =
      ∑ J ∈ idealsUpTo K (x / Ideal.absNorm D), W (Ideal.absNorm J / (x / Ideal.absNorm D)) := by
  have hp := absNorm_pos hD
  rw [← sum_filter]
  symm
  refine sum_bij (fun J _ => D * J) ?_ ?_ ?_ ?_
  · intro J hJ
    rw [mem_idealsUpTo_iff] at hJ
    refine mem_filter.2 ⟨mem_idealsUpTo_iff.2 ⟨mul_ne_zero hD hJ.1, ?_⟩, dvd_mul_right _ _⟩
    rw [map_mul, Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ hp).1 hJ.2
  · intro a _ b _ h
    exact mul_left_cancel₀ hD h
  · intro I hI
    obtain ⟨h1, J, rfl⟩ := mem_filter.1 hI
    rw [mem_idealsUpTo_iff] at h1
    refine ⟨J, mem_idealsUpTo_iff.2 ⟨right_ne_zero_of_mul h1.1, ?_⟩, rfl⟩
    rw [le_div_iff₀ hp, mul_comm, ← Nat.cast_mul, ← map_mul]
    exact h1.2
  · intro J _
    rw [map_mul, Nat.cast_mul, div_div_eq_mul_div, mul_comm]

open scoped Classical in
theorem log_absNorm_eq_sum {x : ℝ} {I : Ideal (𝓞 K)} (hI : I ∈ idealsUpTo K x) :
    Real.log (Ideal.absNorm I) = ∑ P ∈ (idealsUpTo K x).filter (fun P => P.IsPrime),
      ∑ k ∈ range ⌊x⌋₊, if P ^ (k + 1) ∣ I then Real.log (Ideal.absNorm P) else 0 := by
  obtain ⟨h0, hx⟩ := mem_idealsUpTo_iff.1 hI
  have hn0 : Ideal.absNorm I ≠ 0 := fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)
  have hle : ∀ D : Ideal (𝓞 K), D ∣ I → Ideal.absNorm D ≤ ⌊x⌋₊ := fun D hD =>
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (map_dvd _ hD)).trans (Nat.le_floor hx)
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have key : ∀ P ∈ (idealsUpTo K x).filter (fun P => P.IsPrime),
      (∑ k ∈ range ⌊x⌋₊, if P ^ (k + 1) ∣ I then Real.log (Ideal.absNorm P) else 0) =
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P) := by
    intro P hP
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    have hP0 := (mem_idealsUpTo_iff.1 h1).1
    have hpr : Prime P := Ideal.prime_of_isPrime hP0 h2
    have hc : ∀ k : ℕ, P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := fun k => by
      rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hpr.irreducible h0,
        normalize_eq, Nat.cast_le]
    have hb : (normalizedFactors I).count P ≤ ⌊x⌋₊ := by
      have := hle _ ((hc _).2 le_rfl)
      rw [map_pow] at this
      exact (Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm ⟨P, h2, hP0⟩)).le.trans this
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    rw [← card_range ((normalizedFactors I).count P)]
    congr 1
    ext k
    simp only [mem_filter, mem_range, hc]
    omega
  rw [sum_congr rfl key]
  have hsub : (normalizedFactors I).toFinset ⊆ (idealsUpTo K x).filter (fun P => P.IsPrime) := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hpr := prime_of_normalized_factor P hP
    refine mem_filter.2 ⟨mem_idealsUpTo_iff.2 ⟨hpr.ne_zero, ?_⟩, Ideal.isPrime_of_prime hpr⟩
    exact (Nat.cast_le.2 (hle _ (dvd_of_mem_normalizedFactors hP))).trans (Nat.floor_le hx0)
  rw [← sum_subset hsub fun P _ hP => by
    rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hP
    simp [hP]]
  have e : I = ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P := by
    rw [← Finset.prod_multiset_count]
    exact (associated_iff_eq.1 (prod_normalizedFactors h0)).symm
  conv_lhs => rw [e]
  rw [map_prod, Nat.cast_prod, Real.log_prod]
  · exact sum_congr rfl fun P _ => by rw [map_pow, Nat.cast_pow, Real.log_pow]
  · intro P hP
    rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (absNorm_pos (mem_idealsUpTo_iff.1 (mem_filter.1 (hsub hP)).1).1).ne'

theorem sum_vonMangoldt_rpow_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    ∑ m ∈ Icc 1 N, vonMangoldt m * (m : ℝ) ^ (-θ) ≤ C * (N : ℝ) ^ (1 - θ) := by
  set c : ℝ := Real.log 4 + 4 with hc
  have hc0 : 0 ≤ c := by positivity
  set r : ℝ := (2 : ℝ) ^ (θ - 1) with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 < r := by positivity
  refine ⟨2 * c / (1 - r), div_nonneg (by positivity) (by linarith), fun N => ?_⟩
  set C := 2 * c / (1 - r) with hC
  have hC0 : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have hCe : C * r + 2 * c = C := by rw [hC]; field_simp [(sub_pos.2 hr1).ne']; ring
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  have hN' : (0 : ℝ) < N := by positivity
  have e : Icc 1 N = Icc 1 (N / 2) ∪ Ioc (N / 2) N := by
    ext m; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 (N / 2)) (Ioc (N / 2) N) := by
    rw [disjoint_left]; intro m; simp only [mem_Icc, mem_Ioc]; omega
  rw [e, sum_union hd]
  have a1 := ih (N / 2) (by omega)
  have a2 : ((N / 2 : ℕ) : ℝ) ^ (1 - θ) ≤ r * (N : ℝ) ^ (1 - θ) := by
    calc _ ≤ ((N : ℝ) / 2) ^ (1 - θ) := Real.rpow_le_rpow (by positivity) Nat.cast_div_le (by linarith)
      _ = _ := by
        rw [Real.div_rpow hN'.le (by norm_num), hr, ← neg_sub 1 θ, Real.rpow_neg (by norm_num), div_eq_inv_mul]
  have a3 : ∑ m ∈ Ioc (N / 2) N, vonMangoldt m * (m : ℝ) ^ (-θ) ≤ c * N * (2 * (N : ℝ) ^ (-θ)) := by
    calc _ ≤ ∑ m ∈ Ioc (N / 2) N, vonMangoldt m * (2 * (N : ℝ) ^ (-θ)) := by
          refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
          have hm' : (N : ℝ) / 2 ≤ m := by
            have := (mem_Ioc.1 hm).1
            have h2 : N ≤ 2 * m := by omega
            have : (N : ℝ) ≤ 2 * m := by exact_mod_cast h2
            linarith
          calc _ ≤ ((N : ℝ) / 2) ^ (-θ) := Real.rpow_le_rpow_of_nonpos (by positivity) hm' (by linarith)
            _ = 2 ^ θ * (N : ℝ) ^ (-θ) := by
              rw [Real.div_rpow hN'.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
                mul_comm]
            _ ≤ _ := by
              gcongr
              simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1.le
      _ ≤ _ := by
          rw [← sum_mul]
          gcongr
          refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hN'.le)
          rw [Chebyshev.psi, Nat.floor_natCast]
          exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _))
            fun _ _ _ => vonMangoldt_nonneg
  have a4 : (N : ℝ) * (N : ℝ) ^ (-θ) = (N : ℝ) ^ (1 - θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hN', Real.rpow_one]
  have a5 := mul_le_mul_of_nonneg_left a2 hC0
  calc _ ≤ C * (r * (N : ℝ) ^ (1 - θ)) + c * N * (2 * (N : ℝ) ^ (-θ)) := by linarith
    _ = (C * r + 2 * c) * (N : ℝ) ^ (1 - θ) := by rw [← a4]; ring
    _ = _ := by rw [hCe]

theorem sum_vonMangoldt_div_sq_le : ∃ C : ℝ, ∀ N : ℕ, ∑ m ∈ Icc 1 N, vonMangoldt m * (1 / (m : ℝ) ^ 2) ≤ C := by
  have hs : Summable fun m : ℕ => 2 * (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left 2
  refine ⟨_, fun N => le_trans (sum_le_sum fun m hm => ?_) (hs.sum_le_tsum _ fun _ _ => by positivity)⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.1 hm).1
  have h1 : vonMangoldt m ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    refine vonMangoldt_le_log.trans ((Real.log_le_rpow_div hm'.le (by norm_num : (0 : ℝ) < 1 / 2)).trans ?_)
    apply le_of_eq; ring
  have e : (m : ℝ) ^ (-(3 / 2 : ℝ)) = (m : ℝ) ^ (1 / 2 : ℝ) * (1 / (m : ℝ) ^ 2) := by
    rw [show (-(3 / 2 : ℝ)) = 1 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub hm', Real.rpow_natCast]; ring
  rw [e, ← mul_assoc]
  gcongr

end Science.Nagell
