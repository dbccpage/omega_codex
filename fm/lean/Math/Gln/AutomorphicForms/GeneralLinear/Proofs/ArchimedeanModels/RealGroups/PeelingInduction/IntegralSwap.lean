import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.EntireIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EntireQuotient

open Filter Complex MeasureTheory Set Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerMellinFubini
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (Hyp iteratedDeriv_integral₂)

theorem core {X : Type} [MeasurableSpace X] {lam : Measure X} (w1 w2 : X → ℂ) (K1 K2 : X → ℂ → ℂ)
    (h1 : ∀ s₀, ∃ g r, Hyp lam w1 K1 g s₀ r) (h2 : ∀ s₀, ∃ g r, Hyp lam w2 K2 g s₀ r) (σ : ℝ)
    (heq : ∀ s : ℂ, σ < s.re → ∫ x, w1 x * K1 x s ∂lam = ∫ x, w2 x * K2 x s ∂lam) (ν : ℕ) (s₀ : ℂ) :
    ∫ x, w1 x * iteratedDeriv ν (K1 x) s₀ ∂lam = ∫ x, w2 x * iteratedDeriv ν (K2 x) s₀ ∂lam := by
  have d1 : Differentiable ℂ (fun s => ∫ x, w1 x * K1 x s ∂lam) := fun s => by
    obtain ⟨g, r, h⟩ := h1 s
    exact (h.hd (mem_ball_self (half_pos h.r0))).differentiableAt
  have d2 : Differentiable ℂ (fun s => ∫ x, w2 x * K2 x s ∂lam) := fun s => by
    obtain ⟨g, r, h⟩ := h2 s
    exact (h.hd (mem_ball_self (half_pos h.r0))).differentiableAt
  have e := GeneralLinearForms.Proofs₂.ParameterGodementJacquet.id_right d1 d2 σ heq
  obtain ⟨g, r, h⟩ := h1 s₀
  obtain ⟨g', r', h'⟩ := h2 s₀
  rw [← iteratedDeriv_integral₂ ν K1 g r h, e, iteratedDeriv_integral₂ ν K2 g' r' h']

theorem swap {X T : Type} [MeasurableSpace X] [MeasurableSpace T] (lam : Measure X) (ν : Measure T) [SFinite lam] [SFinite ν]
    (w : X → ℂ) (Φ : X → T → ℂ) (χ : T → ℂ)
    (hm : AEStronglyMeasurable (fun p : X × T => w p.1 * (Φ p.1 p.2 * χ p.2)) (lam.prod ν))
    (hmt : ∀ x, AEStronglyMeasurable (fun t => Φ x t * χ t) ν)
    (hi : ∀ x, Integrable (fun t => ‖Φ x t‖ * ‖χ t‖) ν) (G : X → ℝ) (hG : ∀ x, ∫ t, ‖Φ x t‖ * ‖χ t‖ ∂ν ≤ G x)
    (hGi : Integrable (fun x => ‖w x‖ * G x) lam) :
    ∫ x, w x * ∫ t, Φ x t * χ t ∂ν ∂lam = ∫ t, χ t * ∫ x, w x * Φ x t ∂lam ∂ν := by
  have I : Integrable (Function.uncurry fun x t => w x * (Φ x t * χ t)) (lam.prod ν) := by
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · refine Integrable.const_mul ?_ (w x)
      exact (hi x).mono' (hmt x) (Eventually.of_forall fun t => by rw [norm_mul])
    · refine hGi.mono' hm.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
      have e : ∀ t, ‖w x * (Φ x t * χ t)‖ = ‖w x‖ * (‖Φ x t‖ * ‖χ t‖) := fun t => by rw [norm_mul, norm_mul]
      simp only [e]
      rw [integral_const_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun t => by positivity))]
      exact mul_le_mul_of_nonneg_left (hG x) (norm_nonneg _)
  have s := integral_integral_swap (f := fun x t => w x * (Φ x t * χ t)) I
  simp only [integral_const_mul] at s
  rw [s]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only []
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only []
  ring

end GeneralLinearForms.Proofs₂.WhittakerMellinFubini
