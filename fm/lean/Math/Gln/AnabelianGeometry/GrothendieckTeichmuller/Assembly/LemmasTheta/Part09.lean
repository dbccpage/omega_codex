import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part08
import Mathlib.Topology.Algebra.Polynomial
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
variable {K : Type} [Field K] (ι : K →+* ℂ)

theorem eval_sub_leading_term_le_eventually (g : K[X]) {d : ℕ} (hd : 0 < d) (hg : g.natDegree ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in Bornology.cobounded ℂ, 1 ≤ ‖t‖ ∧
      ‖g.eval₂ ι t - ι (g.coeff d) * t ^ d‖ ≤ δ * ‖t‖ ^ d := by
  obtain ⟨A, -, h⟩ := norm_eval_sub_coeff_mul_pow_le (g.map ι) d (natDegree_map_le.trans hg)
  filter_upwards [eventually_cobounded_le_norm 1, eventually_cobounded_le_norm (A / δ)] with t h1 h2
  refine ⟨h1, ?_⟩
  have e := h t h1
  rw [eval_map, coeff_map] at e
  refine e.trans ?_
  have hAt : A ≤ δ * ‖t‖ := by rw [div_le_iff₀ hδ] at h2; linarith
  calc A * ‖t‖ ^ (d - 1) ≤ (δ * ‖t‖) * ‖t‖ ^ (d - 1) :=
        mul_le_mul_of_nonneg_right hAt (by positivity)
    _ = δ * ‖t‖ ^ d := by rw [← pow_sub_one_mul hd.ne' ‖t‖]; ring

theorem eventually_norm_eval2_lt_mul_pow (g : K[X]) {d : ℕ} (hd : 0 < d) (hg : g.natDegree ≤ d) (hdeg : g.degree < d)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in Bornology.cobounded ℂ, ‖g.eval₂ ι t‖ < ε * ‖t‖ ^ d := by
  filter_upwards [eval_sub_leading_term_le_eventually ι g hd hg (half_pos hε)] with t ⟨h1, h⟩
  rw [coeff_eq_zero_of_degree_lt hdeg, map_zero, zero_mul, sub_zero] at h
  have : 0 < ‖t‖ ^ d := pow_pos (by linarith) d
  nlinarith

theorem eventually_norm_eval_lt_mul_pow (g : K[X]) {d : ℕ} (hd : 0 < d) (hg : g.natDegree ≤ d) :
    ∀ᶠ R in atTop, ∀ᶠ t in Bornology.cobounded ℂ, ‖g.eval₂ ι t‖ < R * ‖t‖ ^ d := by
  filter_upwards [eventually_gt_atTop (‖ι (g.coeff d)‖ + 1)] with R hR
  filter_upwards [eval_sub_leading_term_le_eventually ι g hd hg one_pos] with t ⟨h1, h⟩
  have hp : 0 < ‖t‖ ^ d := pow_pos (by linarith) d
  have h3 := norm_sub_norm_le (g.eval₂ ι t) (ι (g.coeff d) * t ^ d)
  rw [norm_mul, norm_pow] at h3
  nlinarith [mul_pos (sub_pos.2 hR) hp]

end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
