import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part09
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
variable {K : Type} [Field K] (ι : K →+* ℂ)

theorem eventually_mul_pow_lt_norm_eval_or_degree_lt (g : K[X]) {d : ℕ} (hd : 0 < d) (hg : g.natDegree ≤ d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ t in Bornology.cobounded ℂ,
      ε * ‖t‖ ^ d < ‖g.eval₂ ι t‖ ∨ g.degree < d := by
  by_cases hc : g.coeff d = 0
  · have hdeg : g.degree < d := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rcases hm.eq_or_lt with rfl | hlt
      · exact hc
      · exact coeff_eq_zero_of_natDegree_lt (hg.trans_lt hlt)
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Or.inr hdeg
  · have hc' : 0 < ‖ι (g.coeff d)‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hc)
    filter_upwards [Ioo_mem_nhdsGT (half_pos hc')] with ε hε
    filter_upwards [eval_sub_leading_term_le_eventually ι g hd hg (half_pos hc')] with t ⟨h1, h⟩
    left
    have hp : 0 < ‖t‖ ^ d := pow_pos (by linarith) d
    have h3 := norm_sub_norm_le (ι (g.coeff d) * t ^ d) (g.eval₂ ι t)
    rw [norm_mul, norm_pow, norm_sub_rev] at h3
    nlinarith [mul_lt_mul_of_pos_right hε.2 hp]

theorem eventually_norm_mul_add_eval2_lt_norm_mul (δ : K) (h : K[X]) {d : ℕ} (hd : 0 < d) (hh : h.natDegree ≤ d) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in Bornology.cobounded ℂ, ∀ p : ℂ, ε * ‖t‖ ^ d ≤ ‖p‖ →
      ‖ι δ * p + h.eval₂ ι t‖ < ‖t * p‖ := by
  have hC0 : 0 ≤ ‖ι (h.coeff d)‖ + 1 := by positivity
  filter_upwards [eval_sub_leading_term_le_eventually ι h hd hh one_pos,
    eventually_cobounded_le_norm (‖ι δ‖ + (‖ι (h.coeff d)‖ + 1) / ε + 1)] with t ⟨h1, hb⟩ h2 p hp
  have htd : 0 < ‖t‖ ^ d := pow_pos (by linarith) d
  have hp0 : 0 < ‖p‖ := lt_of_lt_of_le (mul_pos hε htd) hp
  have h3 := norm_sub_norm_le (h.eval₂ ι t) (ι (h.coeff d) * t ^ d)
  rw [norm_mul, norm_pow] at h3
  have hht : ‖h.eval₂ ι t‖ ≤ (‖ι (h.coeff d)‖ + 1) * ‖t‖ ^ d := by linarith
  have hCp : (‖ι (h.coeff d)‖ + 1) * ‖t‖ ^ d ≤ (‖ι (h.coeff d)‖ + 1) / ε * ‖p‖ := by
    calc (‖ι (h.coeff d)‖ + 1) * ‖t‖ ^ d = (‖ι (h.coeff d)‖ + 1) / ε * (ε * ‖t‖ ^ d) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (div_nonneg hC0 hε.le)
  rw [norm_mul t p]
  calc ‖ι δ * p + h.eval₂ ι t‖ ≤ ‖ι δ‖ * ‖p‖ + (‖ι (h.coeff d)‖ + 1) / ε * ‖p‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        linarith
    _ < ‖t‖ * ‖p‖ := by
        nlinarith [mul_pos (show 0 < ‖t‖ - ‖ι δ‖ - (‖ι (h.coeff d)‖ + 1) / ε by linarith) hp0]

theorem eventually_lt_norm_eval_of_ne_zero (q : K[X]) (hq : q ≠ 0) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ t in Bornology.cobounded ℂ, θ < ‖q.eval₂ ι t‖ := by
  by_cases h0 : 0 < (q.map ι).degree
  · refine Eventually.of_forall fun θ => ?_
    have := (q.map ι).tendsto_norm_atTop h0 (z := fun t => t) tendsto_norm_cobounded_atTop
    filter_upwards [this.eventually_gt_atTop θ] with t ht
    rwa [eval_map] at ht
  · have hC := eq_C_of_degree_le_zero (not_lt.1 h0)
    have hm : q.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).2 hq
    have ha : 0 < ‖(q.map ι).coeff 0‖ := by
      refine norm_pos_iff.2 fun h => hm ?_
      rw [hC, h, C_0]
    filter_upwards [Ioo_mem_nhdsGT ha] with θ hθ
    refine Eventually.of_forall fun t => ?_
    rw [← eval_map, hC, eval_C]
    exact hθ.2

end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
