import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficients
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.RestrictedSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.CocyclePullback

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.J Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem multiIndexTotalDegree_eq_degree₃ (I : Fin g →₀ ℕ) : multiIndexTotalDegree I = I.degree := by
  rw [multiIndexTotalDegree_eq_sum, Finsupp.degree_eq_sum]

theorem taylor_term_eq_zero_of_not_le {z : Fin g → ℂ_[p]} (f : MvPowerSeries (Fin g) ℂ_[p]) {I J : Fin g →₀ ℕ}
    (h : ¬ ∀ i, I i ≤ J i) :
    coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i) = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi]; simp), mul_zero]

theorem multiIndexTotalDegree_le_of_le {I J : Fin g →₀ ℕ} (h : ∀ i, I i ≤ J i) : multiIndexTotalDegree I ≤ multiIndexTotalDegree J := by
  rw [multiIndexTotalDegree_eq_sum, multiIndexTotalDegree_eq_sum]
  exact Finset.sum_le_sum fun i _ => h i

theorem taylorSeriesAt_mem_tateAlgebraEqualRadius {r : ℝ} (hr : 0 < r) {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r)
    {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    taylorSeriesAt z f ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
  classical
  refine mem_of_tend ?_
  have ht := tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra hf
  have h0 : ∀ t : Fin g →₀ ℕ, 0 ≤ ‖coeff t (taylorSeriesAt z f)‖ * r ^ multiIndexTotalDegree t :=
    fun t => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => lt_of_lt_of_le ha (h0 t),
    fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have hB : {J : Fin g →₀ ℕ | ¬ (‖coeff J f‖ * r ^ multiIndexTotalDegree J < ε / 2)}.Finite :=
    Filter.eventually_cofinite.1 (ht.eventually (gt_mem_nhds hε2))
  set M := hB.toFinset.sup multiIndexTotalDegree with hM
  have hdeg : ∀ᶠ I : Fin g →₀ ℕ in cofinite, M < multiIndexTotalDegree I := by
    have := AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_deg_cofinite (h := g) |>.eventually (eventually_gt_atTop M)
    filter_upwards [this] with I hI
    rw [multiIndexTotalDegree_eq_degree₃]
    exact hI
  filter_upwards [hdeg] with I hI
  have hpos : 0 < r ^ multiIndexTotalDegree I := pow_pos hr _
  have hle : ‖taylorCoeffAt z f I‖ ≤ ε / 2 / r ^ multiIndexTotalDegree I := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun J => ?_
    by_cases hIJ : ∀ i, I i ≤ J i
    · rw [le_div_iff₀ hpos]
      refine (AbsoluteGrothendieck.MultivariableSenOperator.J.norm_taylorCoeffAt_term_le hr hz f I J).trans ?_
      have hJ : J ∉ hB.toFinset := by
        intro hJ
        have := Finset.le_sup (f := multiIndexTotalDegree) hJ
        have := multiIndexTotalDegree_le_of_le hIJ
        omega
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hJ
      exact hJ.le
    · rw [taylor_term_eq_zero_of_not_le f hIJ, norm_zero]
      positivity
  calc ‖coeff I (taylorSeriesAt z f)‖ * r ^ multiIndexTotalDegree I = ‖taylorCoeffAt z f I‖ * r ^ multiIndexTotalDegree I := rfl
    _ ≤ ε / 2 / r ^ multiIndexTotalDegree I * r ^ multiIndexTotalDegree I := mul_le_mul_of_nonneg_right hle hpos.le
    _ = ε / 2 := div_mul_cancel₀ _ hpos.ne'
    _ < ε := half_lt_self hε

theorem T_gauss' {r : ℝ} (hr : 0 < r) {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r)
    {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    polyradiusGaussNorm (fun _ => r) (taylorSeriesAt z f) ≤ polyradiusGaussNorm (fun _ => r) f := by
  refine polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le (polyradiusGaussNorm_const_radius_nonneg r f) fun t => ?_
  have h := norm_taylorCoeffAt_le hr hz hf t
  have hpos : 0 < r ^ multiIndexTotalDegree t := pow_pos hr _
  rw [le_div_iff₀ hpos] at h
  exact h

theorem taylorSeriesAt_mem_and_gaussNorm_le {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') {z : Fin g → ℂ_[p]}
    (hz : ∀ i, ‖z i‖ ≤ r') {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r') :
    taylorSeriesAt z f ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧
      polyradiusGaussNorm (fun _ => r) (taylorSeriesAt z f) ≤ polyradiusGaussNorm (fun _ => r') f := by
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  have h1 := taylorSeriesAt_mem_tateAlgebraEqualRadius hr' hz hf
  have h2 := AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.tate_restricted_of_radius_le_and_polyradiusGaussNorm_le hr hrr h1
  exact ⟨h2.1, h2.2.trans (T_gauss' hr' hz hf)⟩

theorem norm_coeff_taylorSeriesAt_le_one {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ 1) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ J, ‖coeff J f‖ ≤ 1) (I : Fin g →₀ ℕ) : ‖coeff I (taylorSeriesAt z f)‖ ≤ 1 := by
  show ‖taylorCoeffAt z f I‖ ≤ 1
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun J => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ (hf J) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one ℂ_[p] _) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (hz i))

theorem taylorSeriesAt_add {r : ℝ} (hr : 0 < r) {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r)
    {f f' : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) : taylorSeriesAt z (f + f') = taylorSeriesAt z f + taylorSeriesAt z f' := by
  ext K
  rw [map_add, taylorSeriesAt_coeff, taylorSeriesAt_coeff, taylorSeriesAt_coeff, taylorCoeffAt_add hr hz hf hf' K]

theorem taylorShift_C (z : Fin g → ℂ_[p]) (c : ℂ_[p]) : taylorSeriesAt z (C c) = C c := by
  ext K
  rw [taylorSeriesAt_coeff, sub_tzC]

theorem taylorShift_X {r : ℝ} (hr : 0 < r) {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r) (i : Fin g) :
    taylorSeriesAt z (X i) = C (z i) + X i := by
  have h := taylorSeriesAt_X_sub_C hr hz i
  have e : (X i : MvPowerSeries (Fin g) ℂ_[p]) = (X i - C (z i)) + C (z i) := by ring
  rw [e, taylorSeriesAt_add hr hz (sub_mem (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r (z i))) (C_mem_tateAlgebraEqualRadius₅ r (z i)),
    h, taylorShift_C]
  ring

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
