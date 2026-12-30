import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.Uniqueness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem diffQuotientLimitZero_of_two_le_atEveryPrime (hp : 2 ≤ p) : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p := by
  have hp3 : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  exact AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen_atEveryPrime hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)

theorem hasSenWeight_unique_atEveryPrime (hp : 2 ≤ p) (f : padicInertiaSubgroup p → ℂ_[p]) (γ γ' : ℂ_[p])
    (h1 : HasSenWeight p f γ) (h2 : HasSenWeight p f γ') : γ = γ' := by
  obtain ⟨H1, v1, hH1, hv1⟩ := h1
  obtain ⟨H2, v2, hH2, hv2⟩ := h2
  have hc : ∀ σ ∈ H1 ⊓ H2, σ • (v1 - v2) - (v1 - v2) =
      (γ' - γ) * padicLogSeries p ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) := by
    intro σ hσ
    have e1 := hv1 σ hσ.1
    have e2 := hv2 σ hσ.2
    rw [padicInertia_smul_sub₂]
    linear_combination e2 - e1
  suffices hD0 : γ' - γ = 0 from (sub_eq_zero.1 hD0).symm
  refine diffQuotientLimitZero_of_two_le_atEveryPrime hp (H1 ⊓ H2) (v1 - v2) (γ' - γ) (hH1.inter hH2) ?_ ?_
  · intro σ hσ h1
    have h := hc σ hσ
    rw [h1, map_one, padicLogSeries_one, mul_zero] at h
    exact sub_eq_zero.1 h
  · have ht : Tendsto (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ))
        (𝓝[{σ | σ ∈ H1 ⊓ H2 ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 1) :=
      AbsoluteGrothendieck.SenDataFromTilt.J.tendsto_coe_inertiaCyclotomicCharVal_one.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto (fun σ : padicInertiaSubgroup p => 2 * ‖γ' - γ‖ * ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1‖)
        (𝓝[{σ | σ ∈ H1 ⊓ H2 ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0) := by
      have h := ((ht.sub_const 1).norm).const_mul (2 * ‖γ' - γ‖)
      rw [sub_self, norm_zero, mul_zero] at h
      exact h
    refine squeeze_zero' (Eventually.of_forall fun σ => norm_nonneg _) ?_ ht0
    filter_upwards [self_mem_nhdsWithin,
      ht (Metric.closedBall_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))] with σ hσ hb
    obtain ⟨hσH, hσ1⟩ := hσ
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hb
    have hne : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1 ≠ 0 := sub_ne_zero.2 (AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ hσ1)
    rw [hc σ hσH, map_sub, map_one]
    exact norm_inv_mul_padicLogSeries_sub_le _ _ hne hb

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
