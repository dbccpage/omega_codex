import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.IntegerReduction
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open scoped IntermediateField

theorem truncatedSeriesMoving_holds : S.GeneratorAndPrimePowerElement := by
  unfold GeneratorAndPrimePowerElement AllK
  intro K _ _ p hp io
  classical
  have hPp : (PadicEmbeddingPrime io).IsPrime := isPrime_padicEmbeddingPrime io
  have hPb : PadicEmbeddingPrime io ≠ ⊥ := by
    intro h
    have h1 := natCast_mem_padicEmbeddingPrime io
    rw [h, Ideal.mem_bot] at h1
    have h2 : ((p : 𝓞 K) : K) = 0 := by
      rw [h1]; exact map_zero (algebraMap (𝓞 K) K)
    rw [ringOfIntegers_coe_natCast] at h2
    exact hp.out.ne_zero (by exact_mod_cast h2)
  have hmax : (PadicEmbeddingPrime io).IsMaximal := Ideal.IsPrime.isMaximal hPp hPb
  have hc0 : Fintype.card (ClassGroup (𝓞 K)) ≠ 0 := Fintype.card_ne_zero
  obtain ⟨π, hπ⟩ := exists_pow_classNumber_eq_span_singleton (PadicEmbeddingPrime io)
  have hπP : π ∈ PadicEmbeddingPrime io := by
    apply Ideal.pow_le_self hc0
    rw [hπ]; exact Ideal.mem_span_singleton_self π
  have hπ0 : π ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.2 rfl] at hπ
    exact hPb (pow_eq_zero_iff hc0 |>.1 hπ)
  have hπK : (π : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hπ0
  have hq0 : 0 < ‖io (π : K)‖ := norm_pos_iff.2 ((map_ne_zero io).2 hπK)
  have hq1 : ‖io (π : K)‖ < 1 := hπP
  have hone : ∀ z : 𝓞 K, z ∉ PadicEmbeddingPrime io → ‖io (z : K)‖ = 1 := fun z hz =>
    le_antisymm (norm_padicEmbedding_integer_le_one io z) (not_lt.1 hz)
  have hfac := exists_pow_classNumber_eq_pow_mul_not_mem (PadicEmbeddingPrime io) π hπ
  have hdiv : ∀ (w : 𝓞 K) (k : ℕ), ‖io (w : K)‖ ≤ ‖io (π : K)‖ ^ k → π ^ k ∣ w := by
    intro w k hw
    by_cases w0 : w = 0
    · rw [w0]; exact dvd_zero _
    obtain ⟨a, z, hwz, hz⟩ := hfac w w0
    have hn : ‖io (w : K)‖ ^ Fintype.card (ClassGroup (𝓞 K)) = ‖io (π : K)‖ ^ a := by
      have := congrArg (fun t : 𝓞 K => ‖io (t : K)‖) hwz
      simp only [ringOfIntegers_coe_mul, ringOfIntegers_coe_pow, map_mul, map_pow, norm_mul, norm_pow, hone z hz, mul_one] at this
      exact this
    have hka : k * Fintype.card (ClassGroup (𝓞 K)) ≤ a := by
      have : ‖io (π : K)‖ ^ a ≤ ‖io (π : K)‖ ^ (k * Fintype.card (ClassGroup (𝓞 K))) := by
        rw [← hn, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hw _
      exact (pow_le_pow_iff_right_of_lt_one₀ hq0 hq1).1 this
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff hc0, hwz, ← pow_mul]
    exact Dvd.dvd.mul_right (pow_dvd_pow π hka) z
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (Nat.cast_pos.2 hp.out.pos) : (0 : ℝ) < (p : ℝ)⁻¹) hq1
  have hϖ0 : π ^ m ≠ 0 := pow_ne_zero _ hπ0
  have hϖn : ‖io ((π ^ m : 𝓞 K) : K)‖ = ‖io (π : K)‖ ^ m := by rw [ringOfIntegers_coe_pow, map_pow, norm_pow]
  have hpinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
  have hϖu : ¬ IsUnit (π ^ m) := by
    rintro ⟨u, hu⟩
    have h1 : ‖io ((u : 𝓞 K) : K)‖ * ‖io ((↑u⁻¹ : 𝓞 K) : K)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← ringOfIntegers_coe_mul, Units.mul_inv, ringOfIntegers_coe_one, map_one, norm_one]
    have h2 := norm_padicEmbedding_integer_le_one io ((↑u⁻¹ : 𝓞 K))
    have h3 : ‖io ((u : 𝓞 K) : K)‖ < 1 := by rw [hu, hϖn]; exact lt_of_lt_of_le hm hpinv
    nlinarith [norm_nonneg (io ((u : 𝓞 K) : K)), norm_nonneg (io ((↑u⁻¹ : 𝓞 K) : K))]
  obtain ⟨θ, hθ⟩ := exists_integral_primitive_element (K := K)
  obtain ⟨d, hd0, hGd⟩ := exists_denominator_mul_eq_aeval θ hθ
  choose G hG using hGd
  obtain ⟨D4, h4⟩ := exists_bounded_polynomial_of_houseBound θ d G hG
  have hn1 : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨CC, hCC⟩ : ∃ CC : ℕ, CC = D4 + Module.finrank ℚ K + p +
      ⌈house ((π ^ m : 𝓞 K) : K) ^ (Module.finrank ℚ K - 1)⌉₊ +
      ⌈∑ j, house ((RingOfIntegers.basis K j : 𝓞 K) : K)⌉₊ := ⟨_, rfl⟩
  have hθint : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  refine ⟨θ, π ^ m, minpoly ℤ θ, CC, d, hd0, minpoly.monic hθint, minpoly.aeval ℤ θ, ?_, hϖ0,
    by rw [hϖn]; exact hm.le, norm_padicEmbedding_integer_le_one io, ?_, ?_, ?_⟩
  ·
    intro h0
    have hK : Polynomial.aeval (θ : K) (Polynomial.derivative (minpoly ℤ θ)) = 0 := by
      change Polynomial.aeval (algebraMap (𝓞 K) K θ) _ = 0
      rw [Polynomial.aeval_algebraMap_apply, h0, map_zero]
    have e1 : minpoly ℤ (θ : K) = minpoly ℤ θ :=
      minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 K) K) θ
    have e2 : minpoly ℚ (θ : K) = (minpoly ℤ (θ : K)).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe θ)
    have hsep : (minpoly ℚ (θ : K)).Separable := Algebra.IsSeparable.isSeparable ℚ (θ : K)
    apply hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ (θ : K))
    rw [e2, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap, e1]; exact hK
  ·
    intro s y hy
    obtain ⟨F, hF1, hF2, hF3⟩ := h4 s y hy
    exact ⟨F, by omega, fun i => (hF2 i).trans (pow_le_pow_right₀ (by norm_num) (by omega)), hF3⟩
  ·
    intro s R y hy hR
    have hR' : ‖io (y : K)‖ ≤ ‖io (π : K)‖ ^ (m * R) := by rw [hϖn, ← pow_mul] at hR; exact hR
    obtain ⟨y', hy'⟩ := hdiv y (m * R) hR'
    have hyy : y = (π ^ m) ^ R * y' := by rw [hy', ← pow_mul]
    have hH : house ((π ^ m : 𝓞 K) : K) ^ (Module.finrank ℚ K - 1) ≤ 2 ^ CC :=
      le_two_pow_of_ceil_le _ _ (by omega)
    refine ⟨fun y0 => ?_, y', hyy, fun σ => ?_⟩
    · have hy'0 : y' ≠ 0 := by rintro rfl; exact y0 (by rw [hyy, mul_zero])
      have e : Algebra.norm ℚ (y : K) = Algebra.norm ℚ ((π ^ m : 𝓞 K) : K) ^ R * Algebra.norm ℚ (y' : K) := by
        rw [hyy, ringOfIntegers_coe_mul, ringOfIntegers_coe_pow, map_mul, map_pow]
      have h1 := two_le_abs_norm_of_not_isUnit (π ^ m) hϖ0 hϖu
      have h2 := one_le_abs_norm_of_ne_zero y' hy'0
      have h3 : (2 : ℚ) ^ R ≤ |Algebra.norm ℚ (y : K)| := by
        rw [e, abs_mul, abs_pow]
        calc (2 : ℚ) ^ R = 2 ^ R * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 R) h2 (by norm_num) (by positivity)
      have h4' : |(Algebra.norm ℚ (y : K) : ℝ)| ≤ 2 ^ (s * Module.finrank ℚ K) := by
        obtain ⟨σ0⟩ : Nonempty (K →+* ℂ) := inferInstance
        have := norm_norm_le_norm_mul_house_pow (y : K) σ0
        rw [← Rat.norm_cast_real, Real.norm_eq_abs] at this
        calc _ ≤ ‖σ0 (y : K)‖ * house (y : K) ^ (Module.finrank ℚ K - 1) := this
          _ ≤ 2 ^ s * (2 ^ s) ^ (Module.finrank ℚ K - 1) :=
            mul_le_mul (hy σ0) (pow_le_pow_left₀ (house_nonneg _) (house_le_two_pow_of_houseBound hy) _) (pow_nonneg (house_nonneg _) _)
              (by positivity)
          _ = 2 ^ (s * Module.finrank ℚ K) := by
            rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel hn1]
      have h5 : (2 : ℝ) ^ R ≤ 2 ^ (s * Module.finrank ℚ K) := by
        have : (2 : ℝ) ^ R ≤ |(Algebra.norm ℚ (y : K) : ℝ)| := by exact_mod_cast h3
        linarith
      have h6 := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h5
      calc R ≤ s * Module.finrank ℚ K := h6
        _ ≤ CC * s := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    · have hNϖ : (1 : ℝ) ≤ ‖σ ((π ^ m : 𝓞 K) : K)‖ * house ((π ^ m : 𝓞 K) : K) ^ (Module.finrank ℚ K - 1) := by
        have := norm_norm_le_norm_mul_house_pow ((π ^ m : 𝓞 K) : K) σ
        rw [← Rat.norm_cast_real, Real.norm_eq_abs] at this
        have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ ((π ^ m : 𝓞 K) : K) : ℝ)| := by
          have := one_le_abs_norm_of_ne_zero (π ^ m) hϖ0; exact_mod_cast this
        linarith
      have hσ : σ (y : K) = σ ((π ^ m : 𝓞 K) : K) ^ R * σ (y' : K) := by
        rw [hyy, ringOfIntegers_coe_mul, ringOfIntegers_coe_pow, map_mul, map_pow]
      have h1 : 1 ≤ ‖σ ((π ^ m : 𝓞 K) : K)‖ * 2 ^ CC :=
        le_trans hNϖ (mul_le_mul_of_nonneg_left hH (norm_nonneg _))
      calc ‖σ (y' : K)‖ = ‖σ (y' : K)‖ * 1 := (mul_one _).symm
        _ ≤ ‖σ (y' : K)‖ * (‖σ ((π ^ m : 𝓞 K) : K)‖ * 2 ^ CC) ^ R :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (norm_nonneg _)
        _ = ‖σ (y : K)‖ * (2 ^ CC) ^ R := by rw [hσ, norm_mul, norm_pow, mul_pow]; ring
        _ ≤ 2 ^ s * (2 ^ CC) ^ R := mul_le_mul_of_nonneg_right (hy σ) (by positivity)
        _ = 2 ^ (s + CC * R) := by rw [pow_add, pow_mul]
  ·
    intro x hx hx1 R
    have hpR : (0 : ℝ) < ((p : ℝ) ^ R)⁻¹ := inv_pos.2 (pow_pos (by exact_mod_cast hp.out.pos) R)
    obtain ⟨_, ⟨x', rfl⟩, hx'⟩ := Metric.mem_closure_iff.1 hx _ hpR
    rw [dist_eq_norm] at hx'
    have hpR1 : ((p : ℝ) ^ R)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le))
    have hx'1 : ‖io x'‖ ≤ 1 := by
      have : io x' = x + (io x' - x) := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 ?_)
      rw [norm_sub_rev]; linarith
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x'
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hb0
    change (a : K) / (b : K) = x' at hab
    have hab' : (a : K) = x' * b := by rw [← hab, div_mul_cancel₀ _ hbK]
    obtain ⟨k, z, hbz, hzP⟩ := hfac b hb0
    have hz1 := hone z hzP
    have e : ((a * b ^ (Fintype.card (ClassGroup (𝓞 K)) - 1) : 𝓞 K) : K) = x' * (π : K) ^ k * (z : K) := by
      have e1 : ((b ^ Fintype.card (ClassGroup (𝓞 K)) : 𝓞 K) : K) = ((π ^ k * z : 𝓞 K) : K) := by rw [hbz]
      rw [ringOfIntegers_coe_pow, ringOfIntegers_coe_mul, ringOfIntegers_coe_pow] at e1
      rw [ringOfIntegers_coe_mul, ringOfIntegers_coe_pow, hab', mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hc0),
        e1, mul_assoc]
    have key : ‖io ((a * b ^ (Fintype.card (ClassGroup (𝓞 K)) - 1) : 𝓞 K) : K)‖ ≤ ‖io (π : K)‖ ^ k := by
      rw [e, map_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow, hz1, mul_one]
      exact mul_le_of_le_one_left (by positivity) hx'1
    obtain ⟨a', ha'⟩ := hdiv _ k key
    have hx'z : x' * (z : K) = (a' : K) := by
      have e2 : ((a * b ^ (Fintype.card (ClassGroup (𝓞 K)) - 1) : 𝓞 K) : K) = ((π ^ k * a' : 𝓞 K) : K) := by
        rw [ha']
      rw [e, ringOfIntegers_coe_mul, ringOfIntegers_coe_pow] at e2
      apply mul_left_cancel₀ (pow_ne_zero k hπK)
      rw [← e2]; ring
    have hcop : IsCoprime z π := by
      rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      have hπM : π ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self π))
      have hzM : z ∈ M := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self z))
      have hPM : PadicEmbeddingPrime io ≤ M := by
        haveI := hM.isPrime
        apply Ideal.IsPrime.le_of_pow_le (n := Fintype.card (ClassGroup (𝓞 K)))
        rw [hπ, Ideal.span_le, Set.singleton_subset_iff]; exact hπM
      exact hzP (by rw [hmax.eq_of_le hM.ne_top hPM]; exact hzM)
    obtain ⟨u, v, huv⟩ := hcop.pow_right (n := m * R)
    have huvK : (u : K) * z + (v : K) * (π : K) ^ (m * R) = 1 := by
      have := congrArg (fun t : 𝓞 K => (t : K)) huv
      simp only [ringOfIntegers_coe_add, ringOfIntegers_coe_mul, ringOfIntegers_coe_pow, ringOfIntegers_coe_one] at this
      exact this
    have e3 : ((a' * u : 𝓞 K) : K) - x' = -(x' * (v : K) * (π : K) ^ (m * R)) := by
      rw [ringOfIntegers_coe_mul, ← hx'z]
      linear_combination x' * huvK
    have h5 : ‖io ((a' * u : 𝓞 K) : K) - io x'‖ ≤ ((p : ℝ) ^ R)⁻¹ := by
      rw [← map_sub, e3, map_neg, norm_neg, map_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow]
      have hv := norm_padicEmbedding_integer_le_one io v
      calc ‖io x'‖ * ‖io (v : K)‖ * ‖io (π : K)‖ ^ (m * R) ≤ 1 * 1 * ‖io (π : K)‖ ^ (m * R) := by
            gcongr
        _ = (‖io (π : K)‖ ^ m) ^ R := by rw [pow_mul]; ring
        _ ≤ ((p : ℝ)⁻¹) ^ R := pow_le_pow_left₀ (by positivity) hm.le R
        _ = _ := by rw [inv_pow]
    have hy0 : ‖io ((a' * u : 𝓞 K) : K) - x‖ ≤ ((p : ℝ) ^ R)⁻¹ := by
      have : io ((a' * u : 𝓞 K) : K) - x = (io ((a' * u : 𝓞 K) : K) - io x') + (io x' - x) := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h5 ?_)
      rw [norm_sub_rev]; exact hx'.le
    obtain ⟨y, hyb, hyd⟩ := exists_bounded_integer_padic_approximation io R (a' * u)
    have hMb0 : 0 ≤ ∑ j, house ((RingOfIntegers.basis K j : 𝓞 K) : K) :=
      Finset.sum_nonneg fun _ _ => house_nonneg _
    refine ⟨y, fun σ => ?_, ?_⟩
    · have hMb : ∑ j, house ((RingOfIntegers.basis K j : 𝓞 K) : K) ≤ 2 ^ CC := le_two_pow_of_ceil_le _ _ (by omega)
      have hp2 : (p : ℝ) ≤ 2 ^ CC := le_two_pow_of_ceil_le _ _ (by rw [Nat.ceil_natCast]; omega)
      calc _ ≤ (p : ℝ) ^ R * ∑ j, house ((RingOfIntegers.basis K j : 𝓞 K) : K) := hyb σ
        _ ≤ (2 ^ CC) ^ R * 2 ^ CC := mul_le_mul (pow_le_pow_left₀ (by positivity) hp2 R) hMb hMb0 (by positivity)
        _ = 2 ^ (CC * (R + 1)) := by rw [← pow_succ, ← pow_mul]
    · have : io (y : K) - x = (io (y : K) - io ((a' * u : 𝓞 K) : K)) + (io ((a' * u : 𝓞 K) : K) - x) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hyd hy0)

end MumfordTateTateForms.LU.S
