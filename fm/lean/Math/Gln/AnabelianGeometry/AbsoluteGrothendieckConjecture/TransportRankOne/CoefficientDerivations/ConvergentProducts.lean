import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.DiscConvergence

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r : ℝ}

theorem conv_zero_r (g : PowerSeries CC) : Conv 0 g := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [zero_pow (by omega), mul_zero]

theorem convergesOnDisc_mul (hr : 0 ≤ r) {f g : PowerSeries CC} (hf : Conv r f) (hg : Conv r g) : Conv r (f * g) := by
  rcases hr.eq_or_lt with h0 | hr
  · rw [← h0]
    exact conv_zero_r _
  obtain ⟨A, hA⟩ := hf.bddAbove_range
  obtain ⟨B, hB⟩ := hg.bddAbove_range
  have hA' : ∀ n, ‖PowerSeries.coeff n f‖ * r ^ n ≤ max A 0 + 1 := fun n =>
    (hA ⟨n, rfl⟩).trans (by linarith [le_max_left A 0])
  have hB' : ∀ n, ‖PowerSeries.coeff n g‖ * r ^ n ≤ max B 0 + 1 := fun n =>
    (hB ⟨n, rfl⟩).trans (by linarith [le_max_left B 0])
  have hAp : 0 < max A 0 + 1 := by linarith [le_max_right A 0]
  have hBp : 0 < max B 0 + 1 := by linarith [le_max_right B 0]
  unfold Conv
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hf (ε / (2 * (max B 0 + 1))) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hg (ε / (2 * (max A 0 + 1))) (by positivity)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have hrn : 0 < r ^ n := pow_pos hr n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g‖ ≤ ε / 2 / r ^ n := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [norm_mul, le_div_iff₀ hrn, ← hx, pow_add]
    have e : ‖PowerSeries.coeff x.1 f‖ * ‖PowerSeries.coeff x.2 g‖ * (r ^ x.1 * r ^ x.2) =
        (‖PowerSeries.coeff x.1 f‖ * r ^ x.1) * (‖PowerSeries.coeff x.2 g‖ * r ^ x.2) := by ring
    rw [e]
    by_cases h1 : N1 ≤ x.1
    · have hu := hN1 x.1 h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hu
      calc _ ≤ ε / (2 * (max B 0 + 1)) * (max B 0 + 1) :=
            mul_le_mul hu.le (hB' _) (by positivity) (by positivity)
        _ = ε / 2 := by field_simp
    · have hv := hN2 x.2 (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hv
      calc _ ≤ (max A 0 + 1) * (ε / (2 * (max A 0 + 1))) :=
            mul_le_mul (hA' _) hv.le (by positivity) (by positivity)
        _ = ε / 2 := by field_simp
  have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hterm
  rw [PowerSeries.coeff_mul]
  calc _ ≤ ε / 2 / r ^ n * r ^ n := mul_le_mul_of_nonneg_right hsum hrn.le
    _ < ε := by rw [div_mul_cancel₀ _ hrn.ne']; linarith

end
end AbsoluteGrothendieck.TransportRankOne.Der
