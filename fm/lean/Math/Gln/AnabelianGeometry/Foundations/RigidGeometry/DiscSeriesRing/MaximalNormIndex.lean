import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.G.SectionDatumSenTheory

theorem exists_norm_bound_lt_one {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) :
    ∃ r0 : ℝ, 0 ≤ r0 ∧ r0 < 1 ∧ ∀ c ∈ k.1, ‖(c : ℂ_[l])‖ < 1 → ‖c‖ ≤ r0 := by
  let V : Submodule ℚ_[l] ℂ_[l] := k.1.toSubalgebra.toSubmodule
  haveI : FiniteDimensional ℚ_[l] V := k.2
  haveI : ProperSpace V := FiniteDimensional.proper ℚ_[l] V
  have hcl : IsClosed (Metric.ball (0 : V) 1) := by
    have e : Metric.ball (0 : V) 1 = Subtype.val ⁻¹' Metric.ball (0 : ℂ_[l]) 1 := by
      ext x; simp [Metric.mem_ball, dist_zero_right]
    rw [e]; exact (IsUltrametricDist.isClosed_ball _ _).preimage continuous_subtype_val
  have hc : IsCompact (Metric.ball (0 : V) 1) :=
    (isCompact_closedBall 0 1).of_isClosed_subset hcl Metric.ball_subset_closedBall
  obtain ⟨c, hc1, hmax⟩ := hc.exists_isMaxOn ⟨0, Metric.mem_ball_self one_pos⟩ continuous_norm.continuousOn
  refine ⟨‖c‖, norm_nonneg _, by simpa using hc1, fun x hx h => ?_⟩
  have hm : (⟨x, hx⟩ : V) ∈ Metric.ball (0 : V) 1 := by simpa using h
  exact hmax hm

theorem exists_least_index_max_norm {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (f : ℤ → ℂ_[l]) (hk : ∀ i, f i ∈ k.1)
    (hb : ∃ M : ℝ, ∀ i, ‖f i‖ ≤ M) (ht : Tendsto f atBot (𝓝 0)) (hne : ∃ i, f i ≠ 0) :
    ∃ N, f N ≠ 0 ∧ (∀ i, ‖f i‖ ≤ ‖f N‖) ∧ ∀ i < N, ‖f i‖ < ‖f N‖ := by
  obtain ⟨r0, hr0, hr1, hgap⟩ := exists_norm_bound_lt_one k
  obtain ⟨M, hM⟩ := hb
  have hbdd : BddAbove (Set.range fun i => ‖f i‖) := ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i⟩
  obtain ⟨i0, hi0⟩ := hne
  have hs : 0 < ⨆ i, ‖f i‖ := lt_of_lt_of_le (norm_pos_iff.2 hi0) (le_ciSup hbdd i0)
  have hlt : r0 * (⨆ i, ‖f i‖) < ⨆ i, ‖f i‖ := by nlinarith
  obtain ⟨i1, hi1⟩ := exists_lt_of_lt_ciSup hlt
  have hf1 : f i1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hi1; nlinarith
  have hmax : ∀ i, ‖f i‖ ≤ ‖f i1‖ := by
    intro i
    by_contra hcon; push_neg at hcon
    have hfi : f i ≠ 0 := by
      intro h; rw [h, norm_zero] at hcon; exact absurd hcon (not_lt.2 (norm_nonneg _))
    have hpos : 0 < ‖f i‖ := norm_pos_iff.2 hfi
    have hq : ‖f i1 / f i‖ < 1 := by rw [norm_div, div_lt_one hpos]; exact hcon
    have h2 := hgap _ (k.1.div_mem (hk i1) (hk i)) hq
    rw [norm_div, div_le_iff₀ hpos] at h2
    have h3 := le_ciSup hbdd i
    nlinarith [norm_nonneg (f i)]
  have hμ : 0 < ‖f i1‖ := norm_pos_iff.2 hf1
  have hev : ∀ᶠ i in atBot, ‖f i‖ < ‖f i1‖ := by
    have h4 := ht.norm
    rw [norm_zero] at h4
    exact h4.eventually (gt_mem_nhds hμ)
  obtain ⟨B, hB⟩ := Filter.eventually_atBot.1 hev
  obtain ⟨N, hN, hNmin⟩ := Int.exists_least_of_bdd (P := fun i => ‖f i‖ = ‖f i1‖)
    ⟨B, fun i hi => by
      by_contra h; push_neg at h
      have := hB i h.le; rw [hi] at this; exact lt_irrefl _ this⟩ ⟨i1, rfl⟩
  refine ⟨N, ?_, ?_, ?_⟩
  · intro h; rw [h, norm_zero] at hN; linarith
  · intro i; rw [hN]; exact hmax i
  · intro i hi; rw [hN]
    exact lt_of_le_of_ne (hmax i) (fun h => absurd (hNmin i h) (not_le.2 hi))
end PadicSections.G.LocalCurveModels.Q
