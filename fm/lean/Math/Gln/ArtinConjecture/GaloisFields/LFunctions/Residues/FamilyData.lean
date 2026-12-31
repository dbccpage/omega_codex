import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.StepStatement
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

structure Env (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : Prop where
  L2 : 2 ≤ W.𝓛 i
  small : W.ι i + dl W i + W.𝓛 i ^ (-5 : ℝ) ≤ c.ϑ / 10
  dlι : dl W i + W.𝓛 i ^ (-5 : ℝ) < W.ι i
  dl2 : dl W i + W.𝓛 i ^ (-5 : ℝ) ≤ W.𝓛 i ^ (-2 : ℝ)
  dl0 : 0 ≤ dl W i
  H0 : 0 ≤ W.H c i
  L2ϑ : W.𝓛 i ^ (-2 : ℝ) ≤ c.ϑ / 10
  L5 : 0 ≤ W.𝓛 i ^ (-5 : ℝ)
  zero : ∀ π π₁ π₂ z₁ z₂, W.Pool c i π → W.Pool c i π₁ → W.Pool c i π₂ →
    |z₁.im| ≤ 30 * W.H c i → |z₂.im| ≤ 30 * W.H c i → -(W.𝓛 i ^ (-2 : ℝ)) ≤ z₁.re → -(W.𝓛 i ^ (-2 : ℝ)) ≤ z₂.re →
    W.DD π π₁ z₁ = 0 → W.DD π π₂ z₂ = 0 → π₁ = π₂ ∧ z₁ = z₂ ∧ deriv (W.DD π π₁) z₁ ≠ 0
  ch : ∀ π π₁ π₂ z₁ z₂, Couple W c i π π₁ z₁ → Couple W c i π π₂ z₂ → π₁ = π₂ ∧ z₁ = z₂ ∧ Couple W c i π₁ π (conj z₁)

theorem theta_pos' (c : Consts) : 0 < c.ϑ := by unfold Consts.ϑ; positivity

theorem continuousAt_DL_comp (ax : W.Ax c) {π π' : B.Form} (hr : B.rank π ≤ c.R) (hr' : B.rank π' ≤ c.R) {f : ℂ → ℂ} {s0 : ℂ}
    (hf : ContinuousAt f s0) (hre : -c.ϑ ≤ (f s0).re) (h0 : π = π' → f s0 ≠ 0) :
    ContinuousAt (fun s => W.DL π π' (f s)) s0 := by
  have hD : ContinuousAt (fun s => W.DD π π' (f s)) s0 :=
    ((ax.a4.hol π π' hr hr' (f s0) hre).continuousAt).comp hf
  unfold TowerWithFamilies.DL
  by_cases e : π = π'
  · simp only [if_pos e]
    exact (hD.mul (hf.add continuousAt_const)).div hf (h0 e)
  · simp only [if_neg e]
    exact hD

theorem DL_ne_zero_of_DD_ne_zero {π π' : B.Form} {w : ℂ} (hD : W.DD π π' w ≠ 0) (h0 : π = π' → w ≠ 0 ∧ w ≠ -1) : W.DL π π' w ≠ 0 := by
  unfold TowerWithFamilies.DL
  by_cases e : π = π'
  · simp only [if_pos e]
    obtain ⟨a, b⟩ := h0 e
    refine div_ne_zero (mul_ne_zero hD fun h => b ?_) a
    linear_combination h
  · simp only [if_neg e]; exact hD

theorem couple_re (ax : W.Ax c) {π π' : B.Form} {z : ℂ} (hc : Couple W c i π π' z) : z.re ≤ 0 := by
  obtain ⟨hne, hp, hp', hz, -, -⟩ := hc
  by_contra hlt
  have := ax.a4.eq π π' hp.1 hp'.1 z (not_le.1 hlt)
  rw [TowerWithFamilies.DL, if_neg hne, hz] at this
  exact Complex.exp_ne_zero _ this.symm

end ArtinGaloisProofs.ContourResidueLimit
