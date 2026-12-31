import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
open AbsoluteGrothendieck.L0 Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}

omit [CharZero CC] in
theorem conv_finset_sum {ι : Type} (s : Finset ι) {r : ℝ} (hr : 0 < r) (g : ι → PowerSeries CC)
    (hg : ∀ i ∈ s, Conv r (g i)) : Conv r (∑ i ∈ s, g i) := by
  have h1 := tendsto_finset_sum s hg
  rw [Finset.sum_const_zero] at h1
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
  rw [map_sum, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)

omit [CharZero CC] in
theorem conv_powerSeries_C (r : ℝ) (c : CC) : Conv r (C c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [coeff_C, if_neg (by omega), norm_zero, zero_mul]

omit [CharZero CC] in
theorem conv_of_radius_le {r r' : ℝ} (h0 : 0 < r') (hr : r' ≤ r) {g : PowerSeries CC} (hg : Conv r g) : Conv r' g :=
  squeeze_zero (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hr n) (norm_nonneg _)) hg

omit [CharZero CC] in
theorem exists_bound_coeff_of_conv {r : ℝ} {g : PowerSeries CC} (hg : Conv r g) : ∃ M : ℝ, ∀ n, ‖coeff n g‖ * r ^ n ≤ M := by
  obtain ⟨M, hM⟩ := hg.bddAbove_range
  exact ⟨M, fun n => hM ⟨n, rfl⟩⟩

omit [CharZero CC] in
theorem conv_of_bd {r R M : ℝ} (h0 : 0 < r) (hr : r < R) {g : PowerSeries CC}
    (hg : ∀ n : ℕ, ‖coeff n g‖ * R ^ n ≤ M * (n + 1)) : Conv r g := by
  have hR : 0 < R := h0.trans hr
  have hq0 : 0 ≤ r / R := by positivity
  have hq : r / R < 1 := (div_lt_one hR).2 hr
  have h1 := ((tendsto_self_mul_const_pow_of_lt_one hq0 hq).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq)).const_mul M
  rw [add_zero, mul_zero] at h1
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
  calc ‖coeff n g‖ * r ^ n = ‖coeff n g‖ * R ^ n * (r / R) ^ n := by
        rw [div_pow]; field_simp
    _ ≤ M * (n + 1) * (r / R) ^ n := mul_le_mul_of_nonneg_right (hg n) (by positivity)
    _ = _ := by ring

theorem exists_rep_sum_es_mul {ι : Type} (β : (Fin h → ℤ_[p]) → CC) {r : ℝ} (hr : 0 < r) (s : Finset ι)
    (a : ι → Fin h → ℤ_[p]) (g : ι → PowerSeries CC) (hg : ∀ i ∈ s, Conv r (g i)) :
    ∃ T g', Rep β r (∑ i ∈ s, es (β (a i)) * g i) T g' ∧ ∀ ψ : (Fin h → ℤ_[p]) → CC,
      ∑ b ∈ T, ψ b * constantCoeff (g' b) = ∑ i ∈ s, ψ (a i) * constantCoeff (g i) := by
  classical
  refine ⟨s.image a, fun b => ∑ i ∈ s.filter (fun i => a i = b), g i, ⟨?_, fun b _ => ?_⟩, fun ψ => ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := s.image a) (fun i hi => Finset.mem_image_of_mem a hi)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  · exact conv_finset_sum _ hr _ fun i hi => hg i (Finset.mem_filter.1 hi).1
  · rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := s.image a) (fun i hi => Finset.mem_image_of_mem a hi)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

theorem holR_conv {β : (Fin h → ℤ_[p]) → CC} (h0 : β 0 = 0) {r : ℝ} {g : PowerSeries CC} (hg : Conv r g) :
    IsHolomorphicOverRadius β r g :=
  ⟨{0}, fun _ => g, by simp [h0, expSeries_zero₅], fun _ _ => hg⟩

theorem derivative_es (y : CC) : derivative (R := CC) (es y) = C y * es y := by
  ext n
  simp only [es, coeff_derivative, coeff_rescale, coeff_C_mul, coeff_exp, Nat.factorial_succ]
  have h1 : ((n : CC) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h2 : (n.factorial : CC) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [one_div, map_inv₀, map_natCast]
  push_cast
  field_simp
  ring

variable [IsUltrametricDist CC] [CompleteSpace CC]

omit [CharZero CC] [CompleteSpace CC] in
theorem norm_coeff_iterate_derivative_le (g : PowerSeries CC) (n k : ℕ) : ‖coeff k ((derivative (R := CC))^[n] g)‖ ≤ ‖coeff (k + n) g‖ := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, norm_mul]
    have h1 : ‖((k : CC) + 1)‖ ≤ 1 := by exact_mod_cast IsUltrametricDist.norm_natCast_le_one CC (k + 1)
    have h2 := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by ring] at h2
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans h2

omit [CharZero CC] in
theorem exists_conv_derivative_add_mul_eq {r R : ℝ} (h0 : 0 < r) (hr : r < R) {y : CC} (hy : 1 < R * ‖y‖) {g : PowerSeries CC}
    (hg : Conv R g) : ∃ f, Conv r f ∧ derivative (R := CC) f + C y * f = g := by
  have hR : 0 < R := h0.trans hr
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨M, hM⟩ := exists_bound_coeff_of_conv hg
  set q : ℝ := (R * ‖y‖)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hy
  let t : ℕ → ℕ → CC := fun k n => (-y⁻¹) ^ n * coeff k ((derivative (R := CC))^[n] g)
  have ht : ∀ k n, ‖t k n‖ ≤ M / R ^ k * q ^ n := fun k n => by
    have h1 : ‖coeff (k + n) g‖ ≤ M / R ^ (k + n) := (le_div_iff₀ (by positivity)).2 (hM _)
    simp only [t, norm_mul, norm_pow, norm_neg, norm_inv]
    calc ‖y‖⁻¹ ^ n * ‖coeff k ((derivative (R := CC))^[n] g)‖ ≤ ‖y‖⁻¹ ^ n * (M / R ^ (k + n)) :=
          mul_le_mul_of_nonneg_left ((norm_coeff_iterate_derivative_le g n k).trans h1) (by positivity)
      _ = _ := by rw [hq, mul_inv, mul_pow, pow_add, inv_pow, inv_pow]; field_simp
  have hs : ∀ k, Summable fun n => M / R ^ k * q ^ n := fun k => (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hs' : ∀ k, Summable (t k) := fun k => Summable.of_norm_bounded (hs k) (ht k)
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  refine ⟨PowerSeries.mk fun k => y⁻¹ * ∑' n, t k n, conv_of_bd (M := ‖y⁻¹‖ * (M * (1 - q)⁻¹)) h0 hr fun k => ?_, ?_⟩
  · have h1 := tsum_of_norm_bounded (hs k).hasSum (ht k)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at h1
    have h2 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
    rw [coeff_mk, norm_mul]
    calc ‖y⁻¹‖ * ‖∑' n, t k n‖ * R ^ k ≤ ‖y⁻¹‖ * (M / R ^ k * (1 - q)⁻¹) * R ^ k := by gcongr
      _ = ‖y⁻¹‖ * (M * (1 - q)⁻¹) * 1 := by field_simp
      _ ≤ _ := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
  · ext k
    rw [map_add, coeff_derivative, coeff_C_mul, coeff_mk, coeff_mk, (hs' k).tsum_eq_zero_add]
    have h1 : ∀ n, t k (n + 1) = -y⁻¹ * ((k : CC) + 1) * t (k + 1) n := fun n => by
      simp only [t]
      rw [Function.iterate_succ_apply', coeff_derivative]
      ring
    simp only [h1, tsum_mul_left]
    simp only [t, pow_zero, one_mul, Function.iterate_zero, id]
    field_simp
    ring
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
