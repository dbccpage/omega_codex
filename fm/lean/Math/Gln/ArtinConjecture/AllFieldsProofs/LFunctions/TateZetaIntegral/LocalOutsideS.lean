import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.BallIntegrals
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical
open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.TateBallIntegrals

theorem ArtinAllFieldsProofs.Z.X.headTateOut_holds : ArtinAllFieldsProofs.Z.X.HeadTateOut := by
  unfold ArtinAllFieldsProofs.Z.X.HeadTateOut
  intro K _ _ w c hc ϖ hϖ
  have hϖ' : Valued.v (ϖ : w.adicCompletion K) = exp (-1 : ℤ) := hϖ
  set q : ℂ := (nrm K w : ℂ) with hq
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.2 (nrm_ne_zero w)
  have hu : mean w (ArtinAllFieldsProofs.Z.X.indUnits w) = 1 - q⁻¹ := by
    have := mean_shell w 0 1 one_ne_zero
    rw [pow_zero, inv_one, one_mul, ← hq, zero_add, pow_one] at this
    rw [← this]
    congr 1
  have hq1 : (1 : ℝ) < nrm K w := by
    have h0 := nrm_ne_zero w
    have h1 : nrm K w ≠ 1 := by
      simpa [nrm, Ideal.absNorm_eq_one_iff] using w.isPrime.ne_top
    exact_mod_cast (show 1 < nrm K w by omega)
  have hev : ∀ᶠ s in far, ‖(c ϖ : ℂ) * q ^ (-s)‖ < 1 := by
    have h1 : Tendsto (fun r : ℝ => ‖(c ϖ : ℂ)‖ * (nrm K w : ℝ) ^ (-r)) atTop (𝓝 0) := by
      have := (tendsto_rpow_atBot_of_base_gt_one _ hq1).comp tendsto_neg_atTop_atBot
      simpa using this.const_mul ‖(c ϖ : ℂ)‖
    filter_upwards [(h1.eventually_lt_const zero_lt_one).comap Complex.re] with s hs
    rw [norm_mul, hq, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (nrm_ne_zero w)), Complex.neg_re]
    exact hs
  filter_upwards [hev] with s hs
  set φ : w.adicCompletion K → ℂ := (w.adicCompletionIntegers K : Set (w.adicCompletion K)).indicator 1 with hφ
  have hterm : ∀ n : ℕ, mean w ((shell w (n : ℤ)).indicator fun x => φ x * ArtinAllFieldsProofs.Z.X.quasiCharacterFun c x) =
      (c ϖ : ℂ) ^ n * ((q ^ n)⁻¹ - (q ^ (n + 1))⁻¹) := by
    intro n
    rw [← mean_shell w n ((c ϖ : ℂ) ^ n) (pow_ne_zero _ (Units.ne_zero _))]
    congr 1
    refine Set.indicator_congr fun x hx => ?_
    have hx' := (mem_shell w).1 hx
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx'; exact exp_ne_zero hx'.symm
    have hin : x ∈ (w.adicCompletionIntegers K : Set (w.adicCompletion K)) := by
      rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers, hx', ← exp_zero, exp_le_exp]
      omega
    rw [hφ, Set.indicator_of_mem hin, Pi.one_apply, one_mul, ArtinAllFieldsProofs.Z.X.quasiCharacterFun, dif_neg hx0]
    have hu1 : Valued.v (((Units.mk0 x hx0) * (ϖ ^ n)⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0, map_mul, map_inv₀,
        map_pow, hx', hϖ', ← exp_nsmul, ← exp_neg, ← exp_add, ← exp_zero]
      congr 1
      simp
    have h2 := hc _ hu1
    rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at h2
    rw [h2, Units.val_pow_eq_pow_val]
  have hneg : ∀ n : ℤ, n < 0 → mean w ((shell w n).indicator fun x => φ x * ArtinAllFieldsProofs.Z.X.quasiCharacterFun c x) = 0 := by
    intro n hn
    refine Eq.trans (congrArg (mean w) (funext fun x => ?_)) (mean_zero w)
    refine Set.indicator_apply_eq_zero.2 fun hx => ?_
    have hx' := (mem_shell w).1 hx
    rw [hφ, Set.indicator_of_notMem, zero_mul]
    rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers, hx', ← exp_zero, exp_le_exp]
    omega
  unfold zeta
  rw [← Function.Injective.tsum_eq (g := ((↑) : ℕ → ℤ)) Nat.cast_injective]
  · rw [hu, ← hq, ← tsum_geometric_of_norm_lt_one hs, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [hterm, Int.cast_natCast, neg_mul, ← mul_neg, Complex.cpow_nat_mul, mul_pow,
      show -(s - 1) = -s + 1 by ring, Complex.cpow_add _ _ hq0, Complex.cpow_one, mul_pow]
    field_simp
    ring
  · intro n hn
    rcases lt_or_ge n 0 with h | h
    · exact absurd (by simp only [hneg n h, mul_zero]) hn
    · exact ⟨n.toNat, Int.toNat_of_nonneg h⟩
