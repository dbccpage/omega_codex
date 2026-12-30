import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.Averaging

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
open Filter Topology
noncomputable section

theorem cc_lam : Lam_Cut := by
  intro K Γ _ _ _ _ _ _ A la hAx hiso hla hε
  have key : ∀ n : ℕ, ∃ G : K, ∀ σ, ‖la σ - (σ • G - G)‖ ≤ (1/2 : ℝ) ^ n := by
    intro n
    obtain ⟨μ, H, g, hμ, hμb, hH, hg⟩ := hε ((1/2:ℝ)^n) (by positivity)
    obtain ⟨D', hD'⟩ := coboundary_of_coboundary_on_finiteIndex₂ (fun σ => la σ + μ σ)
      (by intro σ τ; simp only [hla, hμ, smul_add]; ring) H hH (-g)
      (by intro σ hσ; show la σ + μ σ = _; rw [hg σ hσ, smul_neg]; ring)
    refine ⟨-D', fun σ => ?_⟩
    have e : la σ - (σ • -D' - -D') = - μ σ := by
      have h1 : la σ + μ σ = D' - σ • D' := hD' σ
      rw [smul_neg]; linear_combination h1
    rw [e, norm_neg]; exact hμb σ
  choose G hG using key
  have hstep : ∀ n, ∃ c : K, (∀ σ : Γ, σ • c = c) ∧
      ‖(G (n+1) - G n) - c‖ ≤ A * (2 * (1/2:ℝ)^n) := by
    intro n
    apply hAx
    intro σ
    have e : σ • (G (n+1) - G n) - (G (n+1) - G n) =
        (la σ - (σ • G n - G n)) - (la σ - (σ • G (n+1) - G (n+1))) := by
      rw [smul_sub]; ring
    rw [e]
    calc _ ≤ ‖la σ - (σ • G n - G n)‖ + ‖la σ - (σ • G (n+1) - G (n+1))‖ := norm_sub_le _ _
      _ ≤ (1/2:ℝ)^n + (1/2:ℝ)^(n+1) := add_le_add (hG n σ) (hG (n+1) σ)
      _ ≤ 2 * (1/2:ℝ)^n := by
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 1/2) n]
  choose c hcinv hcb using hstep
  set G' : ℕ → K := fun n => G n - ∑ j ∈ Finset.range n, c j with hG'
  have hG'd : ∀ (n : ℕ) (σ : Γ), σ • G' n - G' n = σ • G n - G n := by
    intro n σ; simp only [hG', smul_sub, Finset.smul_sum, hcinv]; ring
  have hdist : ∀ n, dist (G' n) (G' (n+1)) ≤ (4 * A) / 2 / 2 ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    have e : G' (n+1) - G' n = (G (n+1) - G n) - c n := by
      simp only [hG', Finset.sum_range_succ]; ring
    rw [e]
    calc _ ≤ A * (2 * (1/2:ℝ)^n) := hcb n
      _ = (4*A)/2/2^n := by rw [one_div_pow]; field_simp; ring
  have hcs : CauchySeq G' := cauchySeq_of_le_geometric_two hdist
  obtain ⟨g, hgl⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨g, fun σ => ?_⟩
  have t1 : Tendsto (fun n => la σ - (σ • G' n - G' n)) atTop (𝓝 (la σ - (σ • g - g))) := by
    have hs : Tendsto (fun n => σ • G' n) atTop (𝓝 (σ • g)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have e : (fun n => ‖σ • G' n - σ • g‖) = fun n => ‖G' n - g‖ := by
        funext n; rw [← smul_sub, hiso]
      rw [e]; exact (tendsto_iff_norm_sub_tendsto_zero).mp hgl
    exact tendsto_const_nhds.sub (hs.sub hgl)
  have t2 : Tendsto (fun n => la σ - (σ • G' n - G' n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1))
    rw [hG'd]; exact hG n σ
  exact sub_eq_zero.mp (tendsto_nhds_unique t1 t2)

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
