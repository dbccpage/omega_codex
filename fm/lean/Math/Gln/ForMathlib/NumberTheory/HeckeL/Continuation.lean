import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Gln.ForMathlib.NumberTheory.HeckeL.Weight

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Science.HeckeL

private theorem differentiable_mellin_of_support {W : ℝ → ℝ} (hW : Continuous W) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0) : Differentiable ℂ (mellin fun y => (W y : ℂ)) := by
  intro s
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    ((continuous_ofReal.comp hW).locallyIntegrable.locallyIntegrableOn _) ?_ (by linarith) ?_
    (by linarith)
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with y hy
    simp [h0 y (.inr hy)]
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with y hy
    simp [h0 y (.inl (le_of_lt hy))]

private theorem mellin_of_bounded {R : ℝ → ℂ} (hR : Measurable R) {C : ℝ}
    (h1 : ∀ y, 0 < y → y ≤ 1 → ‖R y‖ ≤ C) (h2 : ∀ y, 1 < y → R y = 0) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent R s ∧ DifferentiableAt ℂ (mellin R) s ∧ ‖mellin R s‖ ≤ C / s.re := by
  have hb : ∀ y ∈ Ioi (0 : ℝ), ‖R y‖ ≤ (Ioc (0 : ℝ) 1).indicator (fun _ => C) y := fun y hy => by
    by_cases h : y ≤ 1
    · rw [indicator_of_mem (show y ∈ Ioc (0 : ℝ) 1 from ⟨hy, h⟩)]; exact h1 y hy h
    · rw [indicator_of_notMem (fun h' => h h'.2), h2 y (not_le.1 h), norm_zero]
  have hi : IntegrableOn R (Ioi 0) := by
    refine Integrable.mono' (g := (Ioc (0 : ℝ) 1).indicator fun _ => C) ?_
      hR.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hb))
    exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have htop : R =O[atTop] (· ^ (-(s.re + 1))) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with y hy
    simp [h2 y hy]
  have hbot : R =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with y hy
    simpa using h1 y hy.1 hy.2
  refine ⟨mellinConvergent_of_isBigO_rpow hi.locallyIntegrableOn htop (by linarith) hbot hs,
    mellin_differentiableAt_of_isBigO_rpow hi.locallyIntegrableOn htop (by linarith) hbot hs, ?_⟩
  have hI : IntegrableOn (fun y : ℝ => y ^ (s.re - 1) * C) (Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const C).1
  calc _ ≤ ∫ y in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator (fun y => y ^ (s.re - 1) * C) y := by
        refine norm_integral_le_of_norm_le
          (hI.integrable_indicator measurableSet_Ioc).integrableOn
          ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y hy => ?_))
        rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hy, indicator_mul_right _ (fun y : ℝ => y ^ _)]
        simp only [sub_re, one_re]
        exact mul_le_mul_of_nonneg_left (hb y hy) (Real.rpow_nonneg (le_of_lt hy) _)
    _ = C / s.re := by
        rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
          ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
          integral_rpow (.inl (by linarith))]
        simp [Real.zero_rpow hs.ne']
        ring

private theorem mellin_tsum {ι : Type*} [Countable ι] {a : ι → ℂ} {N : ι → ℝ}
    (hN : ∀ i, a i ≠ 0 → 1 ≤ N i) {W : ℝ → ℝ} (hW : Continuous W) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0) {s : ℂ}
    (ha : Summable fun i => ‖a i‖ * N i ^ (-s.re)) :
    mellin (fun y => ∑' i, a i * W (N i * y)) s =
      (∑' i, a i * (N i : ℂ) ^ (-s)) * mellin (fun y => (W y : ℂ)) s := by
  have hW' := mellinConvergent_of_support hW.abs hε (fun y hy => by rw [h0 y hy, abs_zero]) s.re
  have key := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi 0))
    (F := fun i (y : ℝ) => (y : ℂ) ^ (s - 1) • (a i * W (N i * y))) (fun i => ?_) ?_
  · rw [← tsum_mul_right, mellin]
    simp only [smul_eq_mul, ← tsum_mul_left] at key ⊢
    refine key.tsum_eq.symm.trans (tsum_congr fun i => ?_)
    by_cases hi : a i = 0
    · simp [hi]
    · have := mellin_comp_mul_left (fun y => (W y : ℂ)) s (one_pos.trans_le (hN i hi))
      rw [mul_assoc, ← smul_eq_mul ((N i : ℂ) ^ (-s)), ← this, mellin, ← integral_const_mul]
      simp only [smul_eq_mul, mul_left_comm]
  · by_cases hi : a i = 0
    · simp [hi]
    · exact ((MellinConvergent.comp_mul_left (one_pos.trans_le (hN i hi))).2
        (mellinConvergent_of_support hW hε h0 s)).const_smul (a i)
  · refine (ha.mul_right (∫ y in Ioi (0 : ℝ), y ^ (s.re - 1) * |W y|)).congr fun i => ?_
    by_cases hi : a i = 0
    · simp [hi]
    · have hp := one_pos.trans_le (hN i hi)
      have h1 := integral_comp_mul_left_Ioi (fun y : ℝ => y ^ (s.re - 1) * |W y|) 0 hp
      rw [mul_zero, smul_eq_mul] at h1
      have h2 : ∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (s - 1) • (a i * W (N i * y))‖ =
          ‖a i‖ * N i ^ (1 - s.re) * ∫ y in Ioi (0 : ℝ), (N i * y) ^ (s.re - 1) * |W (N i * y)| := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        have h3 : N i ^ (1 - s.re) * N i ^ (s.re - 1) = 1 := by rw [← Real.rpow_add hp]; simp
        simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hy, norm_mul, norm_real, sub_re, one_re,
          Real.norm_eq_abs, Real.mul_rpow hp.le (le_of_lt hy)]
        linear_combination (-(‖a i‖ * y ^ (s.re - 1) * |W (N i * y)|)) * h3
      rw [h2, h1, Real.rpow_sub hp, Real.rpow_neg hp.le, Real.rpow_one]
      field_simp

private theorem exists_remainder {ι : Type*} [Countable ι] {a : ι → ℂ} {N : ι → ℝ}
    (hN : ∀ i, a i ≠ 0 → 1 ≤ N i) (ha : ∀ σ : ℝ, 1 < σ → Summable fun i => ‖a i‖ * N i ^ (-σ))
    {W : ℝ → ℝ} (hW : Continuous W) {ε : ℝ} (hε : 0 < ε) (h0 : ∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0)
    {η : ℝ} (hη : η ≤ 1) {κ : ℂ} {C : ℝ}
    (hT : ∀ y : ℝ, 0 < y → y ≤ 1 → ‖∑' i, a i * W (N i * y) - κ / y‖ ≤ C * y ^ (-η)) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, η < s.re → DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ C / (s.re - η)) ∧
      ∀ s : ℂ, 1 < s.re →
        (∑' i, a i * (N i : ℂ) ^ (-s)) * mellin (fun y => (W y : ℂ)) s = G s + κ / (s - 1) := by
  let T : ℝ → ℂ := fun y => ∑' i, a i * W (N i * y)
  let P : ℝ → ℂ := fun y => κ • (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) y
  have hR {s : ℂ} (hs : η < s.re) := mellin_of_bounded (R := fun y : ℝ => (y : ℂ) ^ (η : ℂ) • (T y - P y))
    (C := C) (s := s - η)
    (by
      refine Measurable.smul (measurable_ofReal.pow_const _) (Measurable.sub (Measurable.tsum fun i => ?_)
        (Measurable.const_smul (Measurable.indicator (measurable_ofReal.pow_const _) measurableSet_Ioc) κ))
      exact Continuous.measurable (by fun_prop))
    (fun y h1 h2 => by
      have h3 : ‖T y - P y‖ ≤ C * y ^ (-η) := by
        simpa [P, indicator_of_mem (show y ∈ Ioc (0 : ℝ) 1 from ⟨h1, h2⟩), cpow_neg_one,
          div_eq_mul_inv] using hT y h1 h2
      rw [norm_smul, norm_cpow_eq_rpow_re_of_pos h1, ofReal_re]
      calc _ ≤ y ^ η * (C * y ^ (-η)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = C := by rw [mul_left_comm, ← Real.rpow_add h1]; simp)
    (fun y hy => by
      have : T y = 0 := by
        refine (tsum_congr fun i => ?_).trans tsum_zero
        by_cases hi : a i = 0
        · simp [hi]
        · simp [h0 _ (.inr (one_le_mul_of_one_le_of_one_le (hN i hi) hy.le))]
      simp [this, P, indicator_of_notMem (show y ∉ Ioc (0 : ℝ) 1 from fun h => hy.not_ge h.2)])
    (by simpa using hs)
  refine ⟨fun s => mellin (fun y : ℝ => (y : ℂ) ^ (η : ℂ) • (T y - P y)) (s - η), fun s hs =>
    ⟨(hR hs).2.1.comp s (f := fun s : ℂ => s - η) (by fun_prop), by simpa using (hR hs).2.2⟩, fun s hs => ?_⟩
  have h1 := hasMellin_cpow_Ioc (-1) (s := s) (by simp; linarith)
  have h2 := hasMellin_const_smul h1.1 κ
  have h4 := MellinConvergent.cpow_smul.1 (hR (hη.trans_lt hs)).1
  rw [sub_add_cancel] at h4
  have h3 := (hasMellin_add h4 h2.1).2
  simp only [P, sub_add_cancel] at h3
  rw [h2.2, h1.2, mellin_tsum hN hW hε h0 (ha _ hs)] at h3
  beta_reduce
  rw [h3, mellin_cpow_smul, sub_add_cancel, smul_eq_mul, ← sub_eq_add_neg, mul_one_div]

theorem exists_continuation_of_bound {ι : Type*} [Countable ι] {a : ι → ℂ} {N : ι → ℝ}
    (hN : ∀ i, a i ≠ 0 → 1 ≤ N i) (ha : ∀ σ : ℝ, 1 < σ → Summable fun i => ‖a i‖ * N i ^ (-σ))
    {W : ℝ → ℝ} (hW : Continuous W) {ε : ℝ} (hε : 0 < ε) (h0 : ∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0)
    {η : ℝ} (hη : η ≤ 1) (hM : ∀ s : ℂ, η < s.re → mellin (fun y => (W y : ℂ)) s ≠ 0)
    {C : ℝ} (hT : ∀ y : ℝ, 0 < y → y ≤ 1 → ‖∑' i, a i * W (N i * y)‖ ≤ C * y ^ (-η)) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {s | η < s.re} ∧
      (∀ s : ℂ, 1 < s.re → L s = ∑' i, a i * (N i : ℂ) ^ (-s)) ∧
      ∀ s : ℂ, η < s.re → ‖L s * mellin (fun y => (W y : ℂ)) s‖ ≤ C / (s.re - η) := by
  obtain ⟨G, hG, e⟩ := exists_remainder hN ha hW hε h0 hη (κ := 0) (by simpa using hT)
  refine ⟨fun s => G s / mellin (fun y => (W y : ℂ)) s, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact ((hG s hs).1.div (differentiable_mellin_of_support hW hε h0 s) (hM s hs)).differentiableWithinAt
  · rw [div_eq_iff (hM s (hη.trans_lt hs)), e s hs, zero_div, add_zero]
  · rw [div_mul_cancel₀ _ (hM s hs)]
    exact (hG s hs).2

theorem exists_continuation {ι : Type*} [Countable ι] {a : ι → ℂ} {N : ι → ℝ}
    (hN : ∀ i, a i ≠ 0 → 1 ≤ N i) (ha : ∀ σ : ℝ, 1 < σ → Summable fun i => ‖a i‖ * N i ^ (-σ))
    {W : ℝ → ℝ} (hW : Continuous W) {ε : ℝ} (hε : 0 < ε) (h0 : ∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0)
    {A : ℕ} (hM : ∀ θ : ℝ, 0 < θ → ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, θ ≤ s.re →
      c ≤ ‖mellin (fun y => (W y : ℂ)) s‖ * (‖s‖ + 2) ^ A)
    {κ : ℂ} {C : ℝ} (hT : ∀ y : ℝ, 0 < y → y ≤ 1 → ‖∑' i, a i * W (N i * y) - κ / y‖ ≤ C) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s | 0 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → E s = (s - 1) * ∑' i, a i * (N i : ℂ) ^ (-s)) ∧
      E 1 * mellin (fun y => (W y : ℂ)) 1 = κ ∧
      ∀ θ : ℝ, 0 < θ → ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, θ ≤ s.re → ‖E s‖ ≤ B * (‖s‖ + 2) ^ (A + 1) := by
  set M := mellin (fun y => (W y : ℂ))
  have hM0 {s : ℂ} (hs : 0 < s.re) : M s ≠ 0 := fun h => by
    obtain ⟨c, hc, H⟩ := hM _ hs
    have := H s le_rfl
    rw [h, norm_zero, zero_mul] at this
    linarith
  obtain ⟨G, hG, e⟩ := exists_remainder hN ha hW hε h0 zero_le_one (κ := κ) (C := C) (by simpa using hT)
  refine ⟨fun s => ((s - 1) * G s + κ) / M s, fun s hs => ?_, fun s hs => ?_, ?_, fun θ hθ => ?_⟩
  · refine (DifferentiableAt.div ?_ (differentiable_mellin_of_support hW hε h0 s)
      (hM0 hs)).differentiableWithinAt
    have := (hG s hs).1
    fun_prop
  · have hs0 : 0 < s.re := by linarith
    have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    rw [div_eq_iff (hM0 hs0), mul_assoc, e s hs]
    field_simp
  · simp [div_mul_cancel₀ _ (hM0 (s := 1) (by simp))]
  · obtain ⟨c, hc, H⟩ := hM θ hθ
    have hC : 0 ≤ C := (norm_nonneg _).trans (hT 1 one_pos le_rfl)
    refine ⟨1 + (C / θ + ‖κ‖) / c, le_add_of_nonneg_right (by positivity), fun s hs => ?_⟩
    have hs0 := hθ.trans_le hs
    have h1 : ‖G s‖ ≤ C / θ := (hG s hs0).2.trans (by rw [sub_zero]; gcongr)
    have h2 : ‖(s - 1) * G s + κ‖ ≤ (C / θ + ‖κ‖) * (‖s‖ + 2) := by
      have h3 : ‖s - 1‖ ≤ ‖s‖ + 2 := (norm_sub_le _ _).trans (by simp)
      have h4 := mul_le_mul h3 h1 (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [norm_nonneg s, norm_nonneg κ]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hM0 hs0))]
    calc _ ≤ (C / θ + ‖κ‖) / c * (‖s‖ + 2) * c := h2.trans_eq (by field_simp)
      _ ≤ (1 + (C / θ + ‖κ‖) / c) * (‖s‖ + 2) * (‖M s‖ * (‖s‖ + 2) ^ A) := by
          gcongr
          · linarith
          · exact H s hs
      _ = _ := by ring

end Science.HeckeL
