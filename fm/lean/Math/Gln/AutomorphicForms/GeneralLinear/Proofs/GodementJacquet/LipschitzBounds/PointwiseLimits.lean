import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LipschitzBoundLimit
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem continuous_of_hasBoundedAutomorphicDerivatives {j : GL (Fin n) ℝ →* G k n} {F : G k n → ℂ} (h : HasBoundedAutomorphicDerivatives j F) : Continuous F := by
  have h1 := (h.2 []).1
  have h2 : wj j [] F = F := by
    funext g
    simp [wj, wd]
  rwa [h2] at h1

variable [AdeleTopologyProperties k]

theorem lim [IsFiniteMeasure (mu0 k n)] {u : ℕ → G k n → ℂ} {φ : G k n → ℂ} {B : ℝ} (hc : ∀ i, Continuous (u i))
    (hb : ∀ i g, ‖u i g‖ ≤ B) (hl : ∀ g, Tendsto (u · g) atTop (𝓝 (φ g))) :
    Tendsto (fun i => n2 (u i)) atTop (𝓝 (n2 φ)) := by
  unfold n2
  refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 2) (fun i => ((hc i).norm.pow 2).aestronglyMeasurable)
    (integrable_const _) (fun i => Eventually.of_forall fun g => ?_) (Eventually.of_forall fun g => ((hl g).norm.pow 2))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb i g) 2

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → SphericalEnergyEstimate → TranslationLipschitzSquareNorm → SphericalFormApproximation → St_lip := by
  intro hslz hen hlip0 hapx n C hn
  obtain ⟨A, hA, hen⟩ := hen n C hn
  obtain ⟨c, δ₀, hc, hδ, hl⟩ := hlip0 n hn
  refine ⟨c * A, δ₀, mul_nonneg hc hA, hδ, ?_⟩
  intro k _ _ _ _ τ e φ l δ h hφ hrot hinf hex hδ' hh
  haveI := (hslz k n hn).1
  obtain ⟨u, B, hu, hlim⟩ := hapx k n τ e φ l hφ hrot hinf
  have hcont : ∀ i, Continuous (u i) := fun i => continuous_of_hasBoundedAutomorphicDerivatives (hu i).1
  have h1 := lim hcont (fun i g => (hu i).2.2.2 g) hlim
  have h2 := lim (u := fun i g => u i (g * infinitePlaceEmbedding _ e h) - u i g) (φ := fun g => φ (g * infinitePlaceEmbedding _ e h) - φ g) (B := B + B)
    (fun i => ((hcont i).comp (continuous_mul_const _)).sub (hcont i))
    (fun i g => (norm_sub_le _ _).trans (add_le_add ((hu i).2.2.2 _) ((hu i).2.2.2 _)))
    (fun g => (hlim _).sub (hlim g))
  have h3 : ∀ i, n2 (fun g => u i (g * infinitePlaceEmbedding _ e h) - u i g) ≤ c * A * δ ^ 2 * n2 (u i) := fun i =>
    (hl k τ e (u i) (A * n2 (u i)) δ h (hu i).1
      (fun p => hen k τ e (u i) l (hu i).1 (hu i).2.1 (hu i).2.2.1 hex p) hδ' hh).trans_eq (by ring)
  exact le_of_tendsto_of_tendsto' h2 (h1.const_mul _) h3

end GeneralLinearForms.GodementJacquet.LipschitzBoundLimit
