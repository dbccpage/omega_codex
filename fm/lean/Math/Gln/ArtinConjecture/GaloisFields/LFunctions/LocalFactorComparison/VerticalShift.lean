import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.NonzeroEntireFunctions
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex Filter Topology

lemma limit_eq {ι : Type} [Fintype ι] (H : (ι → ℂ) → ℂ) (hH : Continuous H) (σ : ι → ℂ)
    (h : ∀ δ > 0, ∃ σ' : ι → ℂ, (∀ i, ‖σ' i - σ i‖ < δ) ∧ H σ' = 0) : H σ = 0 := by
  by_contra hne
  have hpos : 0 < ‖H σ‖ := norm_pos_iff.2 hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hH.continuousAt (‖H σ‖) hpos
  obtain ⟨σ', hσ', h0⟩ := h δ hδ
  have hd : dist σ' σ < δ := by
    rw [dist_pi_lt_iff hδ]
    intro i; rw [dist_eq_norm]; exact hσ' i
  have := hball hd
  rw [h0, dist_eq_norm, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

lemma const_of_shift (f g P Q : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (α : ℂ)
    (h : ∀ (τ : ℝ) (s : ℂ), f (s + α + τ * I) * P s = g (s + α + τ * I) * Q s) (s0 : ℂ) (hs0 : P s0 ≠ 0) :
    ∀ s, f s = Q s0 / P s0 * g s := by
  have hz := zero_of_vertical (hf.sub (hg.const_mul (Q s0 / P s0))) (s0 + α) fun τ => by
    have := h τ s0
    simp only [Pi.sub_apply]
    rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hs0]
    linear_combination this
  intro s
  have := hz s
  simp only [Pi.sub_apply] at this
  exact sub_eq_zero.1 this

end ArtinGaloisProofs.LocalFactorComparisonTwist
