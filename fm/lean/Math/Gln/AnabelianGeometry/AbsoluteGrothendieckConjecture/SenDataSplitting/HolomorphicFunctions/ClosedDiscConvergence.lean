import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r : ℝ} {f g : PowerSeries CC}

theorem fn_conv_bdd (h : Conv r f) : ∃ c : ℝ, 0 < c ∧ ∀ n, ‖PowerSeries.coeff n f‖ * r ^ n ≤ c := by
  obtain ⟨c, hc⟩ := h.bddAbove_range
  exact ⟨max c 1, by positivity, fun n => (hc ⟨n, rfl⟩).trans (le_max_left _ _)⟩
theorem fn_conv_zero : Conv r (0 : PowerSeries CC) := by simp [Conv]
theorem fn_conv_neg (h : Conv r f) : Conv r (-f) := by simpa [Conv] using h
theorem fn_conv_add (hr : 0 ≤ r) (h : Conv r f) (h' : Conv r g) : Conv r (f + g) := by
  have := Tendsto.add h h'
  rw [add_zero] at this
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) this
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)
theorem fn_conv_sub (hr : 0 ≤ r) (h : Conv r f) (h' : Conv r g) : Conv r (f - g) := by
  rw [sub_eq_add_neg]; exact fn_conv_add hr h (fn_conv_neg h')
theorem fn_conv_sum {ι : Type*} (hr : 0 ≤ r) (s : Finset ι) (u : ι → PowerSeries CC)
    (h : ∀ i ∈ s, Conv r (u i)) : Conv r (∑ i ∈ s, u i) :=
  Finset.sum_induction u (Conv r) (fun _ _ => fn_conv_add hr) fn_conv_zero h
theorem fn_conv_C (a : CC) : Conv r (PowerSeries.C a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [PowerSeries.coeff_C, hn.ne']
theorem fn_conv_X : Conv r (PowerSeries.X : PowerSeries CC) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  simp [PowerSeries.coeff_X, hn.ne']
theorem fn_conv_mul (hr : 0 ≤ r) (h : Conv r f) (h' : Conv r g) : Conv r (f * g) := by
  obtain ⟨c, hc, hf⟩ := fn_conv_bdd h
  obtain ⟨c', hc', hg⟩ := fn_conv_bdd h'
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (show 0 < ε / c' by positivity)))
  obtain ⟨N', hN'⟩ := eventually_atTop.mp (h'.eventually (gt_mem_nhds (show 0 < ε / c by positivity)))
  refine ⟨N + N', fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), PowerSeries.coeff_mul]
  obtain ⟨q, hq, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.HasAntidiagonal.antidiagonal n) ⟨(0, n), by simp⟩
    (fun q : ℕ × ℕ => PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g)
  refine (mul_le_mul_of_nonneg_right hle (pow_nonneg hr n)).trans_lt ?_
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [← hq', norm_mul, pow_add, mul_mul_mul_comm]
  by_cases h1 : N ≤ q.1
  · exact (mul_le_mul_of_nonneg_left (hg _) (by positivity)).trans_lt ((lt_div_iff₀ hc').mp (hN _ h1))
  · refine (mul_le_mul_of_nonneg_right (hf _) (by positivity)).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hc).mp (hN' _ (by omega))
theorem fn_conv_divX (hr : 0 < r) (h : Conv r (PowerSeries.X * f)) : Conv r f := by
  have := ((tendsto_add_atTop_iff_nat 1).mpr h).mul_const r⁻¹
  rw [zero_mul] at this
  refine this.congr fun n => ?_
  rw [PowerSeries.coeff_succ_X_mul, pow_succ]; field_simp
theorem fn_conv_deriv (hr : 0 < r) (h : Conv r f) : Conv r (PowerSeries.derivative (R := CC) f) := by
  have := ((tendsto_add_atTop_iff_nat 1).mpr h).mul_const r⁻¹
  rw [zero_mul] at this
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) this
  rw [PowerSeries.coeff_derivative, norm_mul, pow_succ, ← mul_assoc, mul_inv_cancel_right₀ hr.ne']
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) ?_) (pow_nonneg hr.le n)
  exact_mod_cast IsUltrametricDist.norm_natCast_le_one CC (n + 1)
theorem fn_conv_iter (hr : 0 < r) (h : Conv r f) (k : ℕ) :
    Conv r ((PowerSeries.derivative (R := CC))^[k] f) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact fn_conv_deriv hr ih
theorem fn_conv_mono {r' : ℝ} (hr' : 0 ≤ r') (hle : r' ≤ r) (h : Conv r f) : Conv r' f := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr' hle n) (norm_nonneg _)
end
end AbsoluteGrothendieck.W71.Fn
