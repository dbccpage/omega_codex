import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Complex MeasureTheory Set

namespace Science.HeckeL

private theorem one_sub_le_norm_one_sub_cpow {θ : ℝ} {s c : ℂ} (hs : θ ≤ s.re) (hc : ‖c‖ ≤ 1) :
    1 - (2 : ℝ) ^ (-θ) ≤ ‖1 - c * (2 : ℂ) ^ (-s)‖ := by
  have h1 : ‖c * (2 : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-θ) := by
    have : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s).re := by
      simpa using norm_cpow_eq_rpow_re_of_pos (x := 2) two_pos (-s)
    rw [norm_mul, this]
    refine (mul_le_of_le_one_left (by positivity) hc).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by simpa using hs)
  have := norm_sub_norm_le (1 : ℂ) (c * (2 : ℂ) ^ (-s))
  rw [norm_one] at this
  linarith

theorem mellinConvergent_of_support {W : ℝ → ℝ} (hW : Continuous W) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0) (s : ℂ) : MellinConvergent (fun y => (W y : ℂ)) s := by
  have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (W t : ℂ)) (Icc ε 1) := by
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_ofReal_cpow_const _ _ (.inr (hε.trans_le ht.1).ne')).smul
      (continuous_ofReal.comp hW).continuousAt
  refine (h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_)
  rw [h0 t, ofReal_zero, smul_zero]
  by_contra h
  push Not at h
  exact ht.2 ⟨h.1.le, h.2.le⟩

private theorem hasMellin_hat {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun y : ℝ => ((max (1 - y) 0 : ℝ) : ℂ)) s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
  have h3 := hasMellin_sub h1.1 h2.1
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  rw [h1.2, h2.2] at h3
  have e : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
      (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t))
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((max (1 - t) 0 : ℝ) : ℂ)) (Ioi 0) := fun t ht => by
    by_cases h : t ≤ 1
    · simp [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h⟩), h]
    · simp [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h' => h h'.2),
        (not_le.1 h).le]
  refine ⟨h3.1.congr_fun e measurableSet_Ioi, ?_⟩
  rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi e]
  refine h3.2.trans ?_
  field_simp
  ring

private theorem mellin_base {s : ℂ} (hs : 0 < s.re) :
    mellin (fun y : ℝ => ((max 0 (min (2 * y - 1 / 2) (1 - y)) : ℝ) : ℂ)) s * (s * (s + 1)) =
      (1 - 1 * 2 ^ (-s)) * (1 - 1 / 2 * 2 ^ (-s)) := by
  have h := hasMellin_hat hs
  have h2 : HasMellin (fun y : ℝ => ((max (1 - 2 * y) 0 : ℝ) : ℂ)) s
      (2 ^ (-s) * (1 / (s * (s + 1)))) :=
    ⟨(MellinConvergent.comp_mul_left two_pos).2 h.1, by
      rw [mellin_comp_mul_left (fun y : ℝ => ((max (1 - y) 0 : ℝ) : ℂ)) s two_pos, h.2]; simp⟩
  have h4 : HasMellin (fun y : ℝ => ((max (1 - 2 * (2 * y)) 0 : ℝ) : ℂ)) s
      (2 ^ (-s) * (2 ^ (-s) * (1 / (s * (s + 1))))) :=
    ⟨(MellinConvergent.comp_mul_left (f := fun y : ℝ => ((max (1 - 2 * y) 0 : ℝ) : ℂ))
      two_pos).2 h2.1, by
      rw [mellin_comp_mul_left (fun y : ℝ => ((max (1 - 2 * y) 0 : ℝ) : ℂ)) s two_pos, h2.2]; simp⟩
  have h2' := hasMellin_const_smul h2.1 (3 / 2 : ℂ)
  have h4' := hasMellin_const_smul h4.1 (1 / 2 : ℂ)
  have h5 := hasMellin_sub h.1 h2'.1
  have h6 := hasMellin_add h5.1 h4'.1
  rw [h5.2, h2'.2, h4'.2, h.2, h2.2, h4.2] at h6
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have e : mellin (fun y : ℝ => ((max 0 (min (2 * y - 1 / 2) (1 - y)) : ℝ) : ℂ)) s =
      mellin (fun t : ℝ => ((max (1 - t) 0 : ℝ) : ℂ) - (3 / 2 : ℂ) • ((max (1 - 2 * t) 0 : ℝ) : ℂ) +
        (1 / 2 : ℂ) • ((max (1 - 2 * (2 * t)) 0 : ℝ) : ℂ)) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have : max 0 (min (2 * t - 1 / 2) (1 - t)) =
        max (1 - t) 0 - 3 / 2 * max (1 - 2 * t) 0 + 1 / 2 * max (1 - 2 * (2 * t)) 0 := by
      simp only [max_def, min_def]
      split_ifs <;> linarith
    simp only [this, smul_eq_mul]
    push_cast
    ring
  rw [e, h6.2]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem mellin_step {W : ℝ → ℝ} (hW : Continuous W) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0) (hV : ∀ y, y ≤ ε / 2 ∨ 1 ≤ y → ∫ v in y..2 * y, W v = 0)
    {s : ℂ} (hs : 0 < s.re) :
    mellin (fun y : ℝ => ((∫ v in y..2 * y, W v : ℝ) : ℂ)) s * s =
      (1 - 1 * 2 ^ (-s)) * mellin (fun y => (W y : ℂ)) (s + 1) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => ∫ v in y..2 * y, W v) (W (2 * y) * 2 - W y) y := by
    have h1 (x : ℝ) : HasDerivAt (fun y : ℝ => ∫ v in (0 : ℝ)..y, W v) (W x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hW.intervalIntegrable _ _) (hW.stronglyMeasurableAtFilter _ _) hW.continuousAt
    have h2 := ((h1 (2 * y)).comp y ((hasDerivAt_id y).const_mul 2)).sub (h1 y)
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    exact (intervalIntegral.integral_interval_sub_left (hW.intervalIntegrable _ _)
      (hW.intervalIntegrable _ _)).symm
  have hVc : Continuous fun y : ℝ => ∫ v in y..2 * y, W v :=
    continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have c1 := mellinConvergent_of_support hVc (half_pos hε) hV s
  have c2 := mellinConvergent_of_support hW hε h0 (s + 1)
  have c3 := (MellinConvergent.comp_mul_left two_pos).2 c2
  have c4 := hasMellin_sub (hasMellin_const_smul c3 (2 : ℂ)).1 c2
  rw [(hasMellin_const_smul c3 (2 : ℂ)).2,
    mellin_comp_mul_left (fun y => (W y : ℂ)) (s + 1) two_pos] at c4
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := fun y : ℝ => (y : ℂ) ^ s) (u' := fun y : ℝ => s * (y : ℂ) ^ (s - 1))
    (v := fun y : ℝ => ((∫ v in y..2 * y, W v : ℝ) : ℂ))
    (v' := fun y : ℝ => (2 : ℂ) • (W (2 * y) : ℂ) - W y)
    (fun y hy => by
      simpa using (hasStrictDerivAt_cpow_const (c := s) (x := y)
        (ofReal_mem_slitPlane.2 hy)).hasDerivAt.comp_ofReal)
    (fun y _ => (hd y).ofReal_comp.congr_deriv (by simp [mul_comm]))
    (by simpa [MellinConvergent, Pi.mul_def] using c4.1)
    (by
      have := c1.const_mul s
      simpa [mul_assoc, Pi.mul_def, IntegrableOn] using this)
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hε))] with y hy
      simp [hV y (.inl (le_of_lt hy))])
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with y hy
      simp [hV y (.inr hy)])
  have c5 := c4.2
  simp only [mellin, add_sub_cancel_right, smul_eq_mul] at c5 key ⊢
  rw [c5] at key
  simp only [mul_assoc, integral_const_mul] at key
  have h2 : (2 : ℂ) ^ (-(s + 1)) = 2 ^ (-s) / 2 := by
    rw [neg_add, cpow_add _ _ two_ne_zero, cpow_neg_one]; ring
  simp only [ofReal_ofNat, h2] at key
  linear_combination key

theorem exists_weight (k : ℕ) : ∃ (W : ℝ → ℝ) (ε : ℝ) (A : ℕ), 0 < ε ∧ ContDiff ℝ k W ∧
    (∀ y, 0 ≤ W y) ∧ (∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0) ∧
    ∀ θ : ℝ, 0 < θ → ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, θ ≤ s.re →
      c ≤ ‖mellin (fun y => (W y : ℂ)) s‖ * (‖s‖ + 2) ^ A := by
  have hθ' {θ : ℝ} (hθ : 0 < θ) : 0 < 1 - (2 : ℝ) ^ (-θ) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  induction k with
  | zero =>
    refine ⟨fun y => max 0 (min (2 * y - 1 / 2) (1 - y)), 1 / 4, 2, by norm_num,
      contDiff_zero.2 (by fun_prop), fun y => le_max_left _ _, fun y hy => ?_, fun θ hθ =>
        ⟨_, mul_pos (hθ' hθ) (hθ' hθ), fun s hs => ?_⟩⟩
    · refine max_eq_left ?_
      rcases hy with h | h
      · exact min_le_of_left_le (by linarith)
      · exact min_le_of_right_le (by linarith)
    · have := congrArg norm (mellin_base (hθ.trans_le hs))
      rw [norm_mul, norm_mul, norm_mul] at this
      refine (mul_le_mul (one_sub_le_norm_one_sub_cpow (c := 1) hs (by simp))
        (one_sub_le_norm_one_sub_cpow (c := 1 / 2) hs (by norm_num)) (hθ' hθ).le
        (norm_nonneg _)).trans (this.symm.le.trans ?_)
      have := norm_add_le s 1
      rw [norm_one] at this
      rw [sq]
      gcongr <;> linarith
  | succ k ih =>
    obtain ⟨W, ε, A, hε, hW, hW0, h0, hM⟩ := ih
    have hc := hW.continuous
    have hV : ∀ y, y ≤ ε / 2 ∨ 1 ≤ y → ∫ v in y..2 * y, W v = 0 := fun y hy => by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro v hv
      refine h0 v ?_
      rcases hy with h | h
      · exact .inl (hv.2.trans (max_le (by linarith) (by linarith)))
      · exact .inr (le_trans (le_min h (by linarith)) hv.1)
    refine ⟨fun y => ∫ v in y..2 * y, W v, ε / 2, A + 1, half_pos hε, ?_, fun y => ?_, hV,
      fun θ hθ => ?_⟩
    · have h1 : ContDiff ℝ (k + 1 : ℕ) fun y : ℝ => ∫ v in (0 : ℝ)..y, W v := by
        push_cast
        refine contDiff_succ_iff_deriv.2 ⟨fun y => ?_, by simp, ?_⟩
        · exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
            (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).differentiableAt
        · rw [funext fun y => hc.deriv_integral W 0 y]
          exact hW
      have h2 := (h1.comp (contDiff_const.mul contDiff_id : ContDiff ℝ _ fun y : ℝ => 2 * y)).sub h1
      simp only [Function.comp_apply, intervalIntegral.integral_interval_sub_left
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h2
      exact h2
    · rcases le_total y 0 with h | h
      · exact (hV y (.inl (by linarith))).ge
      · exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => hW0 _
    · obtain ⟨c, hc0, hcs⟩ := hM θ hθ
      refine ⟨(1 - 2 ^ (-θ)) * c / 2 ^ A, div_pos (mul_pos (hθ' hθ) hc0) (by positivity),
        fun s hs => ?_⟩
      have e := congrArg norm (mellin_step hc hε h0 hV (hθ.trans_le hs))
      rw [norm_mul, norm_mul] at e
      have h1 := hcs (s + 1) (by simp; linarith)
      have h2 := one_sub_le_norm_one_sub_cpow (c := 1) hs (by simp)
      have h3 := norm_add_le s 1
      rw [norm_one] at h3
      have := norm_nonneg s
      have := (hθ' hθ).le
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ ‖1 - 1 * (2 : ℂ) ^ (-s)‖ * (‖mellin (fun y => (W y : ℂ)) (s + 1)‖ *
            (2 * (‖s‖ + 2)) ^ A) := by
            gcongr
            refine h1.trans ?_
            gcongr
            linarith
        _ = ‖mellin (fun y : ℝ => ((∫ v in y..2 * y, W v : ℝ) : ℂ)) s‖ * ‖s‖ *
            (2 * (‖s‖ + 2)) ^ A := by rw [e]; ring
        _ ≤ ‖mellin (fun y : ℝ => ((∫ v in y..2 * y, W v : ℝ) : ℂ)) s‖ * (‖s‖ + 2) *
            (2 * (‖s‖ + 2)) ^ A := by gcongr; linarith
        _ = _ := by rw [mul_pow]; ring

end Science.HeckeL
