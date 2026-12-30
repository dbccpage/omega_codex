import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.TorsionPoints

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem tay_close {h : ℕ} {z : Fin h → ℂ_[p]} (hz : ∀ i, ‖z i‖ < 1) {r ε : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hzr : ∀ i, ‖z i‖ ≤ r) {N : ℕ} (hN : r ^ N < ε / 2) (hε : 0 < ε)
    (f g : padicIntMvPowerSeries p h) (hfg : ∀ J ∈ multiIndicesDegreeLe h N, ‖coeff J f - coeff J g‖ < ε / 2) :
    ‖padicSeriesTaylorCoeff p z f 0 - padicSeriesTaylorCoeff p z g 0‖ < ε := by
  rw [← polydiscEvalRingHom_apply z hz, ← polydiscEvalRingHom_apply z hz, ← map_sub,
    polydiscEvalRingHom_apply z hz, taylorSeries_apply_eq_taylorCoeffAt]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le fun J => ?_) (half_lt_self hε)
  have ht := norm_taylorCoeffAt_term_le hr0 hzr (MvPowerSeries.map (rankOneBaseCp p).ι (f - g)) 0 J
  have h0 : multiIndexTotalDegree (0 : Fin h →₀ ℕ) = 0 := by rw [multiIndexTotalDegree_eq_sum]; simp
  rw [h0, pow_zero, mul_one, coeff_map, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, map_sub] at ht
  refine ht.trans ?_
  by_cases hJ : J ∈ multiIndicesDegreeLe h N
  · calc ‖coeff J f - coeff J g‖ * r ^ multiIndexTotalDegree J ≤ ‖coeff J f - coeff J g‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1.le) (norm_nonneg _)
      _ ≤ ε / 2 := by rw [mul_one]; exact (hfg J hJ).le
  · rw [mem_multiIndicesDegreeLe_iff, not_le] at hJ
    calc ‖coeff J f - coeff J g‖ * r ^ multiIndexTotalDegree J ≤ 1 * r ^ N :=
          mul_le_mul (PadicInt.norm_le_one _) (pow_le_pow_of_le_one hr0.le hr1.le hJ.le)
            (pow_nonneg hr0.le _) zero_le_one
      _ ≤ ε / 2 := by rw [one_mul]; exact hN.le

theorem taylor_continuous_eval_coeff_padicInt {h : ℕ} (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) :
    Continuous (fun b : (Fin h →₀ ℕ) → ℤ_[p] => padicSeriesTaylorCoeff p z (b : padicIntMvPowerSeries p h) 0) := by
  classical
  obtain ⟨r, hr0, hr1, hzr⟩ := tay_rad z hz
  rw [continuous_iff_continuousAt]
  intro b0
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) hr1
  have hev : ∀ᶠ b in 𝓝 b0, ∀ J ∈ multiIndicesDegreeLe h N, ‖b J - b0 J‖ < ε / 2 := by
    refine (Filter.eventually_all_finset _).2 fun J _ => ?_
    have hc : Continuous fun b : (Fin h →₀ ℕ) → ℤ_[p] => b J - b0 J :=
      (continuous_apply J).sub continuous_const
    have := hc.tendsto b0
    rw [sub_self] at this
    exact this.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact half_pos hε))
  filter_upwards [hev] with b hb
  rw [dist_eq_norm]
  exact tay_close hz hr0 hr1 hzr hN hε b b0 hb

theorem exists_mem_of_antitone_isClosed {h : ℕ} (K : ℕ → Set ((Fin h →₀ ℕ) → ℤ_[p]))
    (hanti : ∀ n, K (n + 1) ⊆ K n) (hne : ∀ n, (K n).Nonempty) (hcl : ∀ n, IsClosed (K n)) :
    ∃ b, ∀ n, b ∈ K n := by
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hanti hne
    (hcl 0).isCompact hcl
  exact ⟨b, Set.mem_iInter.1 hb⟩

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
