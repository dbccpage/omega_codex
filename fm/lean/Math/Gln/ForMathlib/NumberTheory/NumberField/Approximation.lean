import Gln.ForMathlib.NumberTheory.NumberField.Valuations

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain WithZero
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem exists_ne_zero_and_signs (ε : (K →+* ℝ) → Bool) :
    ∃ b : K, b ≠ 0 ∧ ∀ φ : K →+* ℝ, if ε φ then 0 < φ b else φ b < 0 := by
  let s : InfinitePlace K → K := fun v =>
    if ∃ φ : K →+* ℝ, InfinitePlace.mk (Complex.ofRealHom.comp φ) = v ∧ ε φ then 1 else -1
  obtain ⟨b, hb⟩ := (InfinitePlace.denseRange_algebraMap_pi K).exists_dist_lt
    (fun v : InfinitePlace K => WithAbs.toAbs v.1 (s v)) (ε := (1 / 2 : ℝ)) (by norm_num)
  have hd : ∀ v : InfinitePlace K, v (s v - b) < 1 / 2 := by
    intro v
    have := (dist_le_pi_dist _ _ v).trans_lt hb
    rw [dist_eq_norm, WithAbs.norm_eq_apply_ofAbs] at this
    exact this
  refine ⟨b, ?_, fun φ => ?_⟩
  · rintro rfl
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have h := hd v
    have h1 : v (s v) = 1 := by
      rcases (show s v = 1 ∨ s v = -1 by simp only [s]; split_ifs <;> simp) with h' | h' <;>
        rw [h', ← InfinitePlace.norm_embedding_eq] <;> simp
    rw [sub_zero, h1] at h
    norm_num at h
  · have h := hd (InfinitePlace.mk (Complex.ofRealHom.comp φ))
    have hinj : ∀ φ' : K →+* ℝ, InfinitePlace.mk (Complex.ofRealHom.comp φ') =
        InfinitePlace.mk (Complex.ofRealHom.comp φ) → φ' = φ := by
      intro φ' he
      ext x
      rcases InfinitePlace.mk_eq_iff.1 he with h' | h'
      · exact Complex.ofReal_injective (RingHom.congr_fun h' x)
      · have := RingHom.congr_fun h' x
        simpa [ComplexEmbedding.conjugate] using this
    rw [InfinitePlace.apply] at h
    simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, map_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h
    have h' := abs_lt.1 h
    by_cases hε : ε φ = true
    · have hs : s (InfinitePlace.mk (Complex.ofRealHom.comp φ)) = 1 := if_pos ⟨φ, rfl, hε⟩
      rw [hs, map_one] at h'
      simp only [hε, ite_true]
      linarith
    · have hs : s (InfinitePlace.mk (Complex.ofRealHom.comp φ)) = -1 := if_neg
        fun ⟨φ', he, hφ'⟩ => hε (hinj φ' he ▸ hφ')
      rw [hs, map_neg, map_one] at h'
      simp only [hε]
      simp only [Bool.false_eq_true, ite_false]
      linarith

theorem exists_sub_mem_pow_and_signs (T : Finset (NonzeroPrime K)) (t : NonzeroPrime K → 𝓞 K) (n : ℕ) (ε : (K →+* ℝ) → Bool) :
    ∃ y : 𝓞 K, y ≠ 0 ∧ (∀ v ∈ T, y - t v ∈ v.asIdeal ^ n) ∧
      ∀ φ : K →+* ℝ, if ε φ then 0 < φ (y : K) else φ (y : K) < 0 := by
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_and_signs ε
  obtain ⟨d, hd0, b₀, hb₀⟩ := exists_coe_mul_eq_coe b
  obtain ⟨y₀, hy₀⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun v : NonzeroPrime K => v.asIdeal)
    (fun _ => n) (fun v _ => v.prime) (fun _ _ _ _ h h' => h (HeightOneSpectrum.ext h')) (fun v => t v.1)
  have hdK : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hd0
  set c : ℕ := ∏ v ∈ T, Ideal.absNorm v.asIdeal ^ n with hc
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ =>
    pow_ne_zero _ (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  have hq : ∀ φ : K →+* ℝ, 0 < (c : ℝ) * |φ ((d : K) ^ 2 * b)| := fun φ =>
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hc0)
      (abs_pos.2 (by simp [hb0, hdK]))
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have ev : ∀ p q : ℝ, 0 < q → ∀ᶠ N : ℕ in Filter.atTop, p < N * q := fun p q h => by
    obtain ⟨N, hN⟩ := exists_nat_gt (p / q)
    refine Filter.eventually_atTop.2 ⟨N, fun M hM => ?_⟩
    rw [← div_lt_iff₀ h]
    exact hN.trans_le (by exact_mod_cast hM)
  have hv0 : 0 < v₀ ((c : K) * ((d : K) ^ 2 * b)) :=
    InfinitePlace.pos_iff.2 (mul_ne_zero (Nat.cast_ne_zero.2 hc0) (mul_ne_zero (pow_ne_zero _ hdK) hb0))
  obtain ⟨N, hN1, hN2, hN3⟩ := ((Filter.eventually_all.2 fun φ : K →+* ℝ =>
    ev |φ (y₀ : K)| _ (hq φ)).and ((ev (v₀ (y₀ : K)) _ hv0).and (Filter.eventually_gt_atTop 0))).exists
  have hcoe : ((y₀ + (N * c : ℕ) * (d * b₀) : 𝓞 K) : K) = (y₀ : K) + (N * c : ℕ) * ((d : K) ^ 2 * b) := by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_natCast] at hb₀ ⊢
    rw [← hb₀]
    ring
  refine ⟨y₀ + (N * c : ℕ) * (d * b₀), fun h0 => ?_, fun v hv => ?_, fun φ => ?_⟩
  · rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at hcoe
    rw [hcoe] at hN2
    have e : v₀ (-(((N * c : ℕ) : K) * ((d : K) ^ 2 * b))) = (N : ℝ) * v₀ ((c : K) * ((d : K) ^ 2 * b)) := by
      rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
      simp [mul_assoc]
    rw [e] at hN2
    exact lt_irrefl _ hN2
  · have h1 : ((N * c : ℕ) : 𝓞 K) ∈ v.asIdeal ^ n := by
      rw [Nat.cast_mul]
      refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ hv)) ?_)
      rw [Nat.cast_pow]
      exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) n
    have := add_mem (hy₀ v hv) (Ideal.mul_mem_right (d * b₀) _ h1)
    convert this using 1
    ring
  · rw [hcoe, map_add, map_mul, map_natCast, Nat.cast_mul, mul_assoc]
    have hd2 : 0 < φ ((d : K) ^ 2) := by
      rw [map_pow]
      exact sq_pos_of_ne_zero (by simpa using hdK)
    have h1 := hN1 φ
    rw [map_mul, abs_mul, abs_of_pos hd2] at h1
    have h2 := hb φ
    rw [map_mul]
    split_ifs at h2 ⊢
    · rw [abs_of_pos h2] at h1
      linarith [neg_abs_le (φ (y₀ : K))]
    · rw [abs_of_neg h2, mul_neg, mul_neg, mul_neg] at h1
      linarith [le_abs_self (φ (y₀ : K))]

theorem exists_valuation_sub_le_and_signs (T : Finset (NonzeroPrime K)) (x : NonzeroPrime K → K) (k : ℕ) (ε : (K →+* ℝ) → Bool) :
    ∃ a : K, a ≠ 0 ∧ (∀ v ∈ T, v.valuation K (a - x v) ≤ exp (-(k : ℤ))) ∧
      ∀ φ : K →+* ℝ, if ε φ then 0 < φ a else φ a < 0 := by
  obtain ⟨⟨d, hd⟩, hdx⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) T x
  have hz : ∀ v, ∃ z : 𝓞 K, v ∈ T → (z : K) = (d : K) * x v := fun v => by
    by_cases hv : v ∈ T
    · obtain ⟨z, hz⟩ := hdx v hv
      exact ⟨z, fun _ => hz.trans (Algebra.smul_def _ _)⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose z hz using hz
  have hdK : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.ne_zero hd)
  set n := T.sup (fun v => (-log (exp (-(k : ℤ)) * v.valuation K ((d : K) ^ 2))).toNat) with hn
  obtain ⟨y, hy0, hy, hs⟩ := exists_sub_mem_pow_and_signs T (fun v => d * z v) n ε
  refine ⟨(y : K) / (d : K) ^ 2, div_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 hy0) (pow_ne_zero _ hdK),
    fun v hv => ?_, fun φ => ?_⟩
  · have hd2 : v.valuation K ((d : K) ^ 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hdK)
    have h1 := (valuation_coe_le_exp_neg_iff v _ n).2 (hy v hv)
    have hz' := hz v hv
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul] at h1 hz'
    rw [hz'] at h1
    have h2 : (y : K) / (d : K) ^ 2 - x v = ((y : K) - (d : K) * ((d : K) * x v)) / (d : K) ^ 2 := by
      field_simp
    rw [h2, map_div₀, div_le_iff₀ (zero_lt_iff.2 hd2)]
    exact h1.trans (exp_neg_le_of_toNat_neg_log_le (mul_ne_zero exp_ne_zero hd2)
      (Finset.le_sup (f := fun v : NonzeroPrime K => (-log (exp (-(k : ℤ)) * v.valuation K ((d : K) ^ 2))).toNat) hv))
  · have hd2 : 0 < φ ((d : K) ^ 2) := by
      rw [map_pow]
      exact sq_pos_of_ne_zero (by simpa using hdK)
    have h1 := hs φ
    rw [map_div₀]
    split_ifs at h1 ⊢
    · exact div_pos h1 hd2
    · exact div_neg_of_neg_of_pos h1 hd2

end AlgebraicNumberTheory
