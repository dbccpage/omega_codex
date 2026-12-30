import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.StripExponentialBound

theorem bound_closure {G : ℂ → ℂ} (hG : Continuous G) {A : ℝ}
    (h : ∀ u : ℂ, 1 < u.re → ‖G u‖ ≤ A) : ∀ u : ℂ, 1 ≤ u.re → ‖G u‖ ≤ A := by
  intro u hu
  have hlim : Filter.Tendsto (fun n : ℕ => G (u + ((1 : ℝ) / (n + 1) : ℝ))) Filter.atTop (nhds (G u)) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / (n + 1) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n : ℕ => u + (((1 : ℝ) / (n + 1) : ℝ) : ℂ)) Filter.atTop (nhds (u + ((0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp h1)
    have h3 := (hG.tendsto _).comp h2
    simp only [Complex.ofReal_zero, add_zero] at h3
    exact h3
  refine le_of_tendsto (continuous_norm.tendsto _ |>.comp hlim) (Filter.Eventually.of_forall fun n => ?_)
  apply h
  simp only [Complex.add_re, Complex.ofReal_re]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem norm_exp_tsum_le {ι : Type*} {f : ι → ℂ} {b : ι → ℝ} (hb : Summable b) (hfb : ∀ p, ‖f p‖ ≤ b p) :
    ‖Complex.exp (∑' p, f p)‖ ≤ Real.exp (∑' p, b p) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hf : Summable f := Summable.of_norm_bounded hb hfb
  calc (∑' p, f p).re ≤ ‖∑' p, f p‖ := Complex.re_le_norm _
    _ ≤ ∑' p, ‖f p‖ := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hb fun p => by simpa using hfb p)
    _ ≤ ∑' p, b p := Summable.tsum_le_tsum hfb (Summable.of_norm_bounded hb fun p => by simpa using hfb p) hb

end ArtinGaloisProofs.StripExponentialBound
