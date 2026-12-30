import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.Main

noncomputable section
namespace GeneralLinearForms.TwistedTrace.Has
open NumberField IsDedekindDomain Filter Module TensorProduct SteinbergForms.Hasse
open GaussianFoundations.Ideles hiding ord
open GaussianFoundations.Artin (Pos)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] {b : F}

theorem dvd_down {N : ℕ} (n : N ≠ 0) {u : 𝓞 F} (h : (N : 𝓞 K) ∣ algebraMap (𝓞 F) (𝓞 K) u) : (N : 𝓞 F) ∣ u := by
  obtain ⟨c, e⟩ := h
  have n' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 n
  have n'' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 n
  have e' : algebraMap F K (u / N) = c := by
    have := congrArg (algebraMap (𝓞 K) K) e
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) F K, map_mul, map_natCast] at this
    rw [map_div₀, map_natCast, div_eq_iff n', mul_comm]; exact this
  have i : IsIntegral ℤ ((u : F) / N) := (isIntegral_algebraMap_iff (B := K)).1 (e' ▸ c.isIntegral_coe)
  obtain ⟨d, hd⟩ : ∃ d : 𝓞 F, algebraMap _ F d = u / N := ⟨⟨_, i⟩, rfl⟩
  exact ⟨d, RingOfIntegers.ext (by rw [RingOfIntegers.coe_eq_algebraMap (_ * _), map_mul, map_natCast, hd, mul_div_cancel₀ _ n''])⟩

theorem exists_pos {N : ℕ} (n : N ≠ 0) {y : K} (h : y ≠ 0) : ∃ (z : K) (u : 𝓞 F), Pos (y * z) ∧ y * z ≠ 0 ∧ (N : 𝓞 F) ∣ u - 1 ∧ (u : F) = Algebra.norm F z := by
  obtain ⟨a, c, c0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have c0 : (c : K) ≠ 0 := by simpa using nonZeroDivisors.ne_zero c0
  have a0 : (a : K) ≠ 0 := fun z => h (by simp [show algebraMap _ K a = 0 from z])
  have ev : ∀ᶠ j : ℕ in atTop, ∀ φ : K →+* ℝ, -φ (a / c) / (N * φ a ^ 2) < j := eventually_all.2 fun φ => tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have ne : ∀ᶠ j : ℕ in atTop, (j : K) ≠ -1 / (N * (a * c)) := by
    rw [← Nat.cofinite_eq_atTop]
    exact Set.Subsingleton.finite fun i hi j hj => Nat.cast_injective (R := K) ((not_not.1 hi).trans (not_not.1 hj).symm)
  obtain ⟨j, hj, hj'⟩ := (ev.and ne).exists
  have n' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 n
  refine ⟨((1 + N * (j * (a * c)) : 𝓞 K) : K), Algebra.intNorm (𝓞 F) (𝓞 K) (1 + N * (j * (a * c))), fun φ => ?_, mul_ne_zero h fun z => hj' ?_, dvd_down (K := K) n ?_, ?_⟩
  · have p : 0 < N * φ a ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero ((map_ne_zero φ).2 a0))
    have := (div_lt_iff₀ p).1 (hj φ)
    have e : algebraMap _ K a / algebraMap _ K c * ((1 + N * (j * (a * c)) : 𝓞 K) : K) = a / c + j * (N * a ^ 2) := by
      simp; field_simp
    rw [e, map_add, map_mul, map_mul, map_natCast, map_natCast, map_pow]; linarith
  · simp at z; field_simp; linear_combination z
  · rw [map_sub, map_one, algebraMap_intNorm, ← Ideal.Quotient.eq_zero_iff_dvd, map_sub, map_one, map_prod, sub_eq_zero]
    refine Finset.prod_eq_one fun g _ => ?_
    rw [← nsmul_eq_mul, smul_add, smul_one, smul_comm, nsmul_eq_mul]; simp [-map_natCast]
  · exact Algebra.algebraMap_intNorm (K := F) (L := K) _

theorem exists_norm_pos [IsCyclic Gal(K/F)] (h : ∀ v, IsNormAt K v b) (pos : Pos b) : ∃ x : K, Algebra.norm F x = b := by
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨0, by simp⟩
  obtain ⟨L⟩ : Nonempty (GaussianFoundations.Artin.Level F K) := inferInstance
  have hasse := @SteinbergRankThree.Hasse.exists_norm F K _ _ _ _ _ _ _ L
  have l := L.one_lt_pow
  generalize L.r ^ 6 = N at hasse l
  have n : (N : F) ≠ 0 := Nat.cast_ne_zero.2 l.ne_bot
  have p (v : Place F) := norm_pos_iff.2 ((map_ne_zero (algebraMap F (v.adicCompletion F))).2 (div_ne_zero n z))
  obtain ⟨x, near⟩ := exists_norm_near (finite_over F l.ne_bot) (fun v _ => (h v).inv) p
  obtain ⟨u, d, e⟩ := SteinbergRankThree.Hasse.exists_denominator (N := N) (y := (Algebra.norm F x - b⁻¹) / (N / b)) fun v m => by
    rw [map_div₀, norm_div, map_sub, div_le_one (p v)]; exact (near v m).le
  obtain ⟨k, f⟩ := Nat.exists_eq_add_one.2 (finrank_pos (R := F) (M := K))
  obtain ⟨t, y, c, e⟩ : ∃ (t : 𝓞 F) (y : K), (N : 𝓞 F) ∣ t - 1 ∧ (t : F) = b * Algebra.norm F y := by
    refine ⟨(1 + N * (d + u)) * (1 + N * d) ^ k, x * algebraMap F K (1 + N * d), ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_dvd]; simp [-map_natCast]
    · rw [map_mul, Algebra.norm_algebraMap, f]; simp [← e]; field_simp; ring
  obtain ⟨t, y, c, e, tp⟩ : ∃ (t : 𝓞 F) (y : K), (N : 𝓞 F) ∣ t - 1 ∧ (t : F) = b * Algebra.norm F y ∧ Pos (Algebra.norm F y) := by
    have y0 : y ≠ 0 := fun y0 => (GaussianFoundations.Artin.away_span c).ne_zero l (by rw [e, y0]; simp)
    obtain ⟨w, s, wp, w0, c', e'⟩ := exists_pos (F := F) l.ne_bot y0
    refine ⟨t * s, y * w, ?_, ?_, wp.norm w0⟩
    · convert dvd_add (c.mul_right s) c' using 1; ring
    · rw [map_mul (Algebra.norm F), ← mul_assoc, ← e, ← e']; simp
  have t0 := (GaussianFoundations.Artin.away_span c).ne_zero l
  obtain ⟨I, i⟩ := exists_relNorm (K := K) (t := t) (by simpa using t0) fun v => e ▸ ((h v).mul (.norm y)).dvd
  obtain ⟨w, f⟩ := hasse c (fun φ => by rw [e, map_mul]; exact mul_pos (pos φ) (tp φ)) i
  rw [← Algebra.norm_eq_prod_automorphisms, algebraMap.coe_inj] at f
  exact ⟨w * y⁻¹, by rw [map_mul, Algebra.norm_inv, f, e, mul_inv_cancel_right₀ (right_ne_zero_of_mul (e ▸ t0))]⟩

theorem exists_norm' [IsCyclic Gal(K/F)] (h : ∀ v, IsNormAt K v b) (re : ∀ φ : F →+* ℝ, ∃ x, x ^ finrank F K = φ b) : ∃ x : K, Algebra.norm F x = b := by
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨0, by simp⟩
  obtain ev | od := Nat.even_or_odd (finrank F K)
  · refine exists_norm_pos h fun φ => ?_
    obtain ⟨x, e⟩ := re φ
    exact lt_of_le_of_ne (e ▸ ev.pow_nonneg x) ((map_ne_zero φ).2 z).symm
  · obtain ⟨x, e⟩ := exists_norm_pos (K := K) (b := b * b ^ finrank F K) (fun v => (h v).mul (.pow_finrank b)) fun φ => by
      rw [← pow_succ', map_pow]; exact od.add_one.pow_pos ((map_ne_zero φ).2 z)
    exact ⟨x * algebraMap F K b⁻¹, by rw [map_mul, Algebra.norm_algebraMap, e, mul_assoc, ← mul_pow]; simp [z]⟩

end GeneralLinearForms.TwistedTrace.Has
