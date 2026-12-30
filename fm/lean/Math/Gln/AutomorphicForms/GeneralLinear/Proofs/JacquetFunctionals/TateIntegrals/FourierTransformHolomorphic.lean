import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.ZetaBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwining.FibreIntegralBound

open Filter Complex MeasureTheory Set
open scoped Classical ENNReal Topology FourierTransform SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateZetaPartsHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.TateConditionalConvergence GeneralLinearForms.Proofs₂.TateZetaIntegralBound

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def g4 (t : 𝕜) : ℝ := if md t ≤ 1 then 1 * md t ^ (-(3 / 4) : ℝ) else 1 * md t ^ (-2 : ℝ)

lemma fourierMajorant_nonneg (t : 𝕜) : 0 ≤ g4 t := by
  have : 0 ≤ md t := pow_nonneg (norm_nonneg _) _
  unfold g4; split_ifs <;> positivity

lemma Kf_hol (i : ℤ) (w : ℂ → ℂ) (hw : Differentiable ℂ w) (t : 𝕜) : Differentiable ℂ fun s => Kf (i, w s) t := by
  unfold Kf
  have h1 : Differentiable ℂ fun s : ℂ => w s * ((Real.log (md t) : ℝ) : ℂ) := hw.mul (differentiable_const _)
  exact (h1.cexp.const_mul ((cc t / (‖t‖ : ℂ)) ^ i)).div_const _

theorem differentiableAt_tate_integral_family (hint : St_hint) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (φ : ℂ → 𝕜 → ℂ) (i : ℤ) (w : ℂ → ℂ) (hw : Differentiable ℂ w) (s₀ : ℂ) (ε : ℝ) (hε : 0 < ε) (A S : ℝ) (m : ℕ) (hm : S + 1 ≤ m)
    (h1 : ∀ s ∈ Metric.ball s₀ ε, ∀ t, ‖φ s t‖ ≤ A) (h2 : ∀ s ∈ Metric.ball s₀ ε, ∀ t, md t ^ m * ‖φ s t‖ ≤ A)
    (h3 : ∀ s ∈ Metric.ball s₀ ε, 1 / 4 ≤ (w s).re ∧ (w s).re ≤ S) (h4 : ∀ t, DifferentiableOn ℂ (fun s => φ s t) (Metric.ball s₀ ε))
    (h5 : ∀ s ∈ Metric.ball s₀ ε, AEStronglyMeasurable (φ s) μ) : DifferentiableAt ℂ (fun s => Z1 μ (φ s) (i, w s)) s₀ := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (h1 s₀ (Metric.mem_ball_self hε) 0)
  have hi : Integrable (g4 : 𝕜 → ℝ) μ := maj μ 1 (-(3 / 4)) (-2) 1 1 one_pos (by norm_num) (by norm_num)
  simp only [zetaIntegral_eq_integral_additiveKernel]
  refine hint 𝕜 μ (fun t s => φ s t * Kf (i, w s) t) (fun t => A * g4 t) s₀ ε hε (hi.const_mul A) (fun s hs => (h5 s hs).mul (Kf_meas _).aestronglyMeasurable)
    (fun t => (h4 t).mul (Kf_hol i w hw t).differentiableOn) fun t s hs => ?_
  by_cases ht : t = 0
  · subst ht; rw [Kf_zero]; simpa using mul_nonneg hA (fourierMajorant_nonneg _)
  have hp := modulus_unit_pos ht
  obtain ⟨a1, a2⟩ := h3 s hs
  rw [norm_mul, Kf_norm _ ht]
  show ‖φ s t‖ * md t ^ ((w s).re - 1) ≤ _
  unfold g4
  split_ifs with hc
  · rw [one_mul]
    exact mul_le_mul (h1 s hs t) (Real.rpow_le_rpow_of_exponent_ge hp hc (by linarith)) (by positivity) hA
  · rw [one_mul]
    have e : md t ^ ((w s).re - 1) = md t ^ m * md t ^ ((w s).re - 1 - m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp]; congr 1; ring
    rw [e, ← mul_assoc, mul_comm ‖φ s t‖]
    exact mul_le_mul (h2 s hs t) (Real.rpow_le_rpow_of_exponent_le (not_le.1 hc).le (by linarith)) (by positivity) hA

lemma continuous_ek_mul_const (y : 𝕜) : Continuous fun x : 𝕜 => ek (x * y) := by
  unfold ek
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (RCLike.continuous_re.comp (continuous_id.mul continuous_const))))

lemma norm_ek_eq_one (a : 𝕜) : ‖ek a‖ = 1 := by
  unfold ek; rw [Complex.norm_exp]; simp

theorem F1H (hint : St_hint) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ψ : ℂ → 𝕜 → ℂ) (s₀ : ℂ) (ε : ℝ) (B : ℝ) (hc : ∀ s, Continuous (ψ s)) (h2 : ∀ s t, 2 < ‖t‖ → ψ s t = 0)
    (hd : ∀ t, Differentiable ℂ fun s => ψ s t) (hB : ∀ s ∈ Metric.ball s₀ ε, ∀ t, ‖ψ s t‖ ≤ B) (y : 𝕜) : DifferentiableOn ℂ (fun s => F1 μ (ψ s) y) (Metric.ball s₀ ε) := by
  intro s₁ hs₁
  refine DifferentiableAt.differentiableWithinAt ?_
  have hε₁ : 0 < ε - dist s₁ s₀ := by rw [Metric.mem_ball] at hs₁; linarith
  have hsub : Metric.ball s₁ (ε - dist s₁ s₀) ⊆ Metric.ball s₀ ε := Metric.ball_subset_ball' (by linarith)
  unfold F1
  refine hint 𝕜 μ (fun x s => ψ s x * ek (x * y)) (fun x => B * GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.bb x) s₁ _ hε₁ ((GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.integrable_fibre_majorant μ).const_mul B)
    (fun s _ => ((hc s).mul (continuous_ek_mul_const y)).aestronglyMeasurable) (fun x => ((hd x).mul (differentiable_const _)).differentiableOn) fun x s hs => ?_
  rw [norm_mul, norm_ek_eq_one, mul_one]
  unfold GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.bb
  by_cases hx : x ∈ Metric.closedBall (0 : 𝕜) 2
  · rw [Set.indicator_of_mem hx, mul_one]; exact hB s (hsub hs) x
  · rw [Set.indicator_of_notMem hx, mul_zero, h2 s x (by simpa using hx), norm_zero]

lemma differentiable_iL_comp (𝕜 : Type) [RCLike 𝕜] (i : ℤ) (w : ℂ → ℂ) (hw : Differentiable ℂ w) : Differentiable ℂ fun s => iL 𝕜 (i, w s) := by
  unfold iL
  split_ifs
  · exact Complex.differentiable_Gammaℝ_inv.comp (hw.add (differentiable_const ((wt 𝕜 i : ℕ) : ℂ)))
  · exact Complex.differentiable_Gammaℂ_inv.comp (hw.add (differentiable_const (((wt 𝕜 i : ℕ) : ℂ) / 2)))

lemma differentiable_iR_comp (𝕜 : Type) [RCLike 𝕜] (i : ℤ) (w : ℂ → ℂ) (hw : Differentiable ℂ w) : Differentiable ℂ fun s => iR 𝕜 (i, w s) := by
  unfold iR
  exact (differentiable_iL_comp 𝕜 (-i) (fun s => 1 - w s) ((differentiable_const _).sub hw)).const_mul (I ^ (-(wt 𝕜 i : ℤ)))

end GeneralLinearForms.Proofs₂.TateZetaPartsHolomorphy
