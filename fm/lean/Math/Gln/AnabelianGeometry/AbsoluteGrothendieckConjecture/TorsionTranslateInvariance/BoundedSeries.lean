import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r c c' : ℝ} {f g : PowerSeries CC}

theorem bd_mono (h : Bd r c f) (hc : c ≤ c') : Bd r c' f := fun n => (h n).trans hc
theorem bd_nonneg (h : Bd r c f) : 0 ≤ c := by simpa using (norm_nonneg _).trans (by simpa using h 0)
theorem bd_const (h : Bd r c f) : ‖PowerSeries.constantCoeff f‖ ≤ c := by simpa using h 0
theorem bd_zero (hc : 0 ≤ c) : Bd r c (0 : PowerSeries CC) := fun n => by simpa using hc
theorem bd_neg (h : Bd r c f) : Bd r c (-f) := fun n => by simpa using h n
theorem bd_add (hr : 0 ≤ r) (h : Bd r c f) (h' : Bd r c g) : Bd r c (f + g) := fun n => by
  rw [map_add]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr n)).trans ?_
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr n)]
  exact max_le (h n) (h' n)
theorem bd_sub (hr : 0 ≤ r) (h : Bd r c f) (h' : Bd r c g) : Bd r c (f - g) := by
  rw [sub_eq_add_neg]; exact bd_add hr h (bd_neg h')
theorem bd_sum {ι : Type*} (hr : 0 ≤ r) (hc : 0 ≤ c) (s : Finset ι) (u : ι → PowerSeries CC)
    (h : ∀ i ∈ s, Bd r c (u i)) : Bd r c (∑ i ∈ s, u i) :=
  Finset.sum_induction u (Bd r c) (fun _ _ => bd_add hr) (bd_zero hc) h
theorem bd_mul (hr : 0 ≤ r) (h : Bd r c f) (h' : Bd r c' g) : Bd r (c * c') (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  obtain ⟨q, hq, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.HasAntidiagonal.antidiagonal n) ⟨(0, n), by simp⟩
    (fun q : ℕ × ℕ => PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g)
  refine (mul_le_mul_of_nonneg_right hle (pow_nonneg hr n)).trans ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h _) (h' _) (by positivity) (bd_nonneg h)
theorem bd_C (a : CC) : Bd r ‖a‖ (PowerSeries.C a) := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs with h
  · simp [h]
  · simp
theorem bd_one : Bd r 1 (1 : PowerSeries CC) := by simpa using bd_C (r := r) (1 : CC)
theorem bd_X (hr : 0 ≤ r) : Bd r r (PowerSeries.X : PowerSeries CC) := fun n => by
  rw [PowerSeries.coeff_X]; split_ifs with h
  · simp [h]
  · simpa using hr
theorem bd_divX (hr : 0 < r) (h : Bd r c (PowerSeries.X * f)) : Bd r (c / r) f := fun n => by
  have := h (n + 1)
  rw [PowerSeries.coeff_succ_X_mul, pow_succ, ← mul_assoc] at this
  exact (le_div_iff₀ hr).mpr this
theorem bd_deriv (hr : 0 < r) (h : Bd r c f) : Bd r (c / r) (PowerSeries.derivative (R := CC) f) := fun n => by
  have := h (n + 1)
  rw [pow_succ, ← mul_assoc] at this
  refine le_trans ?_ ((le_div_iff₀ hr).mpr this)
  rw [PowerSeries.coeff_derivative, norm_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) ?_) (pow_nonneg hr.le n)
  exact_mod_cast IsUltrametricDist.norm_natCast_le_one CC (n + 1)
theorem bd_eq_zero (hr : 0 < r) (h : ∀ ε : ℝ, 0 < ε → Bd r ε f) : f = 0 := by
  ext n
  have h1 : ‖PowerSeries.coeff n f‖ * r ^ n ≤ 0 := le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε n
  have h2 := pow_pos hr n
  have : ‖PowerSeries.coeff n f‖ ≤ 0 := by
    by_contra hh
    exact absurd h1 (not_le.mpr (mul_pos (not_le.mp hh) h2))
  simpa using this

theorem conv_bd (h : Conv r f) : ∃ c : ℝ, 0 < c ∧ Bd r c f := by
  obtain ⟨c, hc⟩ := h.bddAbove_range
  exact ⟨max c 1, by positivity, fun n => (hc ⟨n, rfl⟩).trans (le_max_left _ _)⟩
theorem conv_zero : Conv r (0 : PowerSeries CC) := by simp [Conv]
theorem conv_neg (h : Conv r f) : Conv r (-f) := by simpa [Conv] using h
theorem conv_add (hr : 0 ≤ r) (h : Conv r f) (h' : Conv r g) : Conv r (f + g) := by
  have := Tendsto.add h h'
  rw [add_zero] at this
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) this
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)
theorem conv_sub (hr : 0 ≤ r) (h : Conv r f) (h' : Conv r g) : Conv r (f - g) := by
  rw [sub_eq_add_neg]; exact conv_add hr h (conv_neg h')
theorem conv_sum {ι : Type*} (hr : 0 ≤ r) (s : Finset ι) (u : ι → PowerSeries CC)
    (h : ∀ i ∈ s, Conv r (u i)) : Conv r (∑ i ∈ s, u i) :=
  Finset.sum_induction u (Conv r) (fun _ _ => conv_add hr) conv_zero h
theorem conv_C (a : CC) : Conv r (PowerSeries.C a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [PowerSeries.coeff_C, hn.ne']
theorem conv_one : Conv r (1 : PowerSeries CC) := by simpa using conv_C (r := r) (1 : CC)
theorem conv_X : Conv r (PowerSeries.X : PowerSeries CC) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  simp [PowerSeries.coeff_X, hn.ne']
theorem conv_mul (hr : 0 ≤ r) (h : Conv r f) (h' : Conv r g) : Conv r (f * g) := by
  obtain ⟨c, hc, hf⟩ := conv_bd h
  obtain ⟨c', hc', hg⟩ := conv_bd h'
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
theorem conv_divX (hr : 0 < r) (h : Conv r (PowerSeries.X * f)) : Conv r f := by
  have := ((tendsto_add_atTop_iff_nat 1).mpr h).mul_const r⁻¹
  rw [zero_mul] at this
  refine this.congr fun n => ?_
  rw [PowerSeries.coeff_succ_X_mul, pow_succ]; field_simp
theorem conv_deriv (hr : 0 < r) (h : Conv r f) : Conv r (PowerSeries.derivative (R := CC) f) := by
  have := ((tendsto_add_atTop_iff_nat 1).mpr h).mul_const r⁻¹
  rw [zero_mul] at this
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) this
  rw [PowerSeries.coeff_derivative, norm_mul, pow_succ, ← mul_assoc, mul_inv_cancel_right₀ hr.ne']
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) ?_) (pow_nonneg hr.le n)
  exact_mod_cast IsUltrametricDist.norm_natCast_le_one CC (n + 1)
end
end AbsoluteGrothendieck.W72
