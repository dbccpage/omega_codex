import Gln.ForMathlib.NumberTheory.PrimeNumberTheorem.Tauberian

open MeasureTheory Filter Topology Set Complex

namespace Science.PrimeNumberTheorem

theorem wiener_ikehara {f : ℕ → ℝ} {A C : ℝ} {G : ℂ → ℂ} (hf : ∀ n, 0 ≤ f n) (hC : 0 < C)
    (hO : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f k ≤ C * n) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hL : ∀ s : ℂ, 1 < s.re → G s = LSeries (fun n => f n) s - A / (s - 1)) :
    Tendsto (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k) / x) atTop (𝓝 A) := by
  set S : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k with hS
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun k _ => hf k
  have hSm : Monotone S := fun x y hxy =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
      fun k _ _ => hf k
  set g : ℝ → ℝ := fun u => S (Real.exp u) / Real.exp u with hg
  have hg0 : ∀ u, 0 ≤ g u := fun u => div_nonneg (hS0 _) (Real.exp_pos u).le
  have hgC : ∀ u, g u ≤ C := fun u => by
    rw [hg, div_le_iff₀ (Real.exp_pos u)]
    exact (hO _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos u).le) hC.le)
  have hgm : Measurable g := (hSm.measurable.comp Real.measurable_exp).div Real.measurable_exp
  have hslow : ∀ x s, 0 ≤ s → g x - C * s ≤ g (x + s) := fun x s hs => by
    have h1 : g x * Real.exp (-s) ≤ g (x + s) := by
      have : g x * Real.exp (-s) = S (Real.exp x) / Real.exp (x + s) := by
        simp only [hg, Real.exp_add, Real.exp_neg]; field_simp
      rw [this]
      exact div_le_div_of_nonneg_right (hSm (Real.exp_le_exp.2 (by linarith))) (Real.exp_pos _).le
    have h2 := Real.add_one_le_exp (-s)
    nlinarith [hg0 x, hgC x]
  have hlap : ∀ s : ℂ, 0 < s.re → ∫ v in Ioi (0 : ℝ), (g v : ℂ) * exp (-(s * v)) =
      LSeries (fun n => f n) (s + 1) / (s + 1) := fun s hs => by
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congrArg re h
      simp at this; linarith
    rw [LSeries_eq_mul_integral_of_nonneg f (r := 1) zero_le_one (by simpa using hs)
      (Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => hf k)]; simpa using hO n)) hf,
      mul_div_cancel_left₀ _ hs1, ← Real.exp_zero, ← integral_comp_exp_Ioi]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [hg, hS, real_smul]
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos v).ne'),
      ← ofReal_log (Real.exp_pos v).le, Real.log_exp,
      show (v : ℂ) * -(s + 1 + 1) = -(s * v) - v - v by ring, exp_sub, exp_sub]
    push_cast
    field_simp
  have key := tendsto_zero_of_laplace (D := (Ioi 0).indicator fun u => g u - A) (m := C)
    (b := C + |A|) (H := fun s => (G (s + 1) - A) / (s + 1))
    ((hgm.sub_const A).indicator measurableSet_Ioi) (fun x => ?_)
    (fun x hx => indicator_of_notMem (by simpa using hx) _) hC (fun x s hx hs => ?_)
    (fun s hs => ?_) ?_
  · have h1 : Tendsto g atTop (𝓝 A) := by
      rw [← tendsto_sub_nhds_zero_iff]
      refine key.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact indicator_of_mem (mem_Ioi.2 hx) _
    refine (h1.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [hg, hS, Real.exp_log hx]
  · by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (hg0 x)]; linarith [hgC x]
    · rw [indicator_of_notMem hx, abs_zero]; positivity
  · rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 (by linarith))]
    linarith [hslow x s hs]
  · have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congrArg re h
      simp at this; linarith
    have hn : (-s).re < 0 := by simpa using hs
    have hi : IntegrableOn (fun v : ℝ => exp (-(s * v))) (Ioi 0) := by
      simpa using integrableOn_exp_mul_complex_Ioi hn 0
    have hv : ∫ v in Ioi (0 : ℝ), exp (-(s * v)) = 1 / s := by
      simpa using integral_exp_mul_complex_Ioi hn 0
    rw [setIntegral_congr_fun (g := fun v : ℝ => (g v : ℂ) * exp (-(s * v)) - A * exp (-(s * v)))
      measurableSet_Ioi fun v hv => by
        simp only [indicator_of_mem hv]; push_cast; ring]
    rw [integral_sub (Integrable.bdd_mul (c := C) (f := fun v : ℝ => (g v : ℂ)) hi
      (measurable_ofReal.comp hgm).aestronglyMeasurable (ae_of_all _ fun v => by
        simpa [abs_of_nonneg (hg0 v)] using hgC v)) (hi.const_mul _), integral_const_mul, hv,
      hlap s hs, hL _ (by simpa using hs), add_sub_cancel_right]
    field_simp; ring
  · refine ContinuousOn.div (ContinuousOn.sub (hG.comp (by fun_prop) fun s hs => ?_)
      continuousOn_const) (by fun_prop) fun s hs h => ?_
    · simpa using hs
    · have := congrArg re h
      simp at this hs; linarith

end Science.PrimeNumberTheorem
