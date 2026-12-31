import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.IntermediateStatements

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.ExteriorApproximation
open Metric Filter Topology
noncomputable section

theorem exteriorApproximation_holds : Tail_Cut := by
  intro E _ _ _ r r' ε f h0 h1 hε ⟨hd, C, hC⟩
  have h0' : 0 < r' := h0.trans h1
  have hmap : ∀ w ∈ ball (0 : ℂ) r⁻¹ \ {0}, w⁻¹ ∈ Out r := by
    intro w hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw.2
    show r < ‖w⁻¹‖
    rw [norm_inv]
    exact (lt_inv_comm₀ h0 hw0).2 (mem_ball_zero_iff.1 hw.1)
  have hg : DifferentiableOn ℂ (fun w : ℂ => f w⁻¹) (ball (0 : ℂ) r⁻¹ \ {0}) :=
    hd.comp (differentiableOn_id.inv fun w hw => hw.2) hmap
  have hb : BddAbove (norm ∘ (fun w : ℂ => f w⁻¹) '' (ball (0 : ℂ) r⁻¹ \ {0})) :=
    ⟨C, by rintro _ ⟨w, hw, rfl⟩; exact hC _ (hmap w hw)⟩
  have hG := Complex.differentiableOn_update_limUnder_of_bddAbove
    (ball_mem_nhds (0 : ℂ) (inv_pos.2 h0)) hg hb
  set G := Function.update (fun w : ℂ => f w⁻¹) 0 (limUnder (𝓝[≠] 0) fun w : ℂ => f w⁻¹) with hGd
  have hlt : r'⁻¹ < r⁻¹ := (inv_lt_inv₀ h0' h0).2 h1
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between hlt
  have hi : 0 < r'⁻¹ := inv_pos.2 h0'
  let R : NNReal := ⟨ρ, (hi.trans hρ1).le⟩
  let R' : NNReal := ⟨r'⁻¹, hi.le⟩
  have hp := (hG.mono (closedBall_subset_ball hρ2 : closedBall (0 : ℂ) (R : ℝ) ⊆ _)).hasFPowerSeriesOnBall
    (show 0 < R from hi.trans hρ1)
  set p := cauchyPowerSeries G 0 R
  have hu := hp.tendstoUniformlyOn (r' := R') (by exact_mod_cast (show R' < R from hρ1))
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.1 hu) ε hε).exists
  refine ⟨fun u => ∑ j ∈ Finset.range n, u ^ (n - j) • p.coeff j, n, by fun_prop, fun u hu' => ?_⟩
  have hu0 : 0 < ‖u‖ := h0'.trans hu'
  have hne : u ≠ 0 := norm_pos_iff.1 hu0
  have hw : u⁻¹ ∈ ball (0 : ℂ) (R' : ℝ) := by
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_inv₀ hu0 h0').2 hu'
  have h2 := hn _ hw
  have e1 : G (0 + u⁻¹) = f u := by
    rw [zero_add, hGd, Function.update_of_ne (inv_ne_zero hne), inv_inv]
  have e2 : p.partialSum n u⁻¹ = (u ^ n)⁻¹ • ∑ j ∈ Finset.range n, u ^ (n - j) • p.coeff j := by
    rw [FormalMultilinearSeries.partialSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_smul,
      pow_sub₀ u hne (Finset.mem_range.1 hj).le, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul, inv_pow]
  rw [e1, e2, dist_comm, dist_eq_norm] at h2
  exact h2.le

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.ExteriorApproximation
