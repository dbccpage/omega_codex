import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TraceExponentialLinearForm

theorem parts {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (L : V →L[ℝ] ℝ) (c : ℂ) (b : V → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hc : HasCompactSupport b) (w : V) :
    ∫ x, exp (c * (L x : ℂ)) * fderiv ℝ b x w ∂μ = -(c * L w) * ∫ x, exp (c * (L x : ℂ)) * b x ∂μ := by
  have hE : ∀ x, HasFDerivAt (fun x => exp (c * (L x : ℂ))) (exp (c * (L x : ℂ)) • (c • (ofRealCLM.comp L))) x := fun x =>
    (((ofRealCLM.comp L).hasFDerivAt (x := x)).const_mul c).cexp
  have hEc : Continuous fun x => exp (c * (L x : ℂ)) := continuous_iff_continuousAt.2 fun x => (hE x).continuousAt
  have hfd : ∀ x, fderiv ℝ (fun x => exp (c * (L x : ℂ))) x w = (c * L w) * exp (c * (L x : ℂ)) := fun x => by
    rw [(hE x).fderiv]; simp; ring
  have hbc : Continuous b := hb.continuous
  have hb' : Continuous fun x => fderiv ℝ b x w := (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : HasCompactSupport fun x => fderiv ℝ b x w := hc.fderiv_apply (𝕜 := ℝ) w
  have i0 : Integrable (fun x => exp (c * (L x : ℂ)) * b x) μ := (hEc.mul hbc).integrable_of_hasCompactSupport hc.mul_left
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) ?_ ((hEc.mul hb').integrable_of_hasCompactSupport hc'.mul_left) i0
    (fun x _ => (hE x).differentiableAt) (fun x _ => (hb.differentiable (by simp)).differentiableAt)]
  · simp only [hfd, mul_assoc]
    rw [integral_const_mul, integral_const_mul]; ring
  · simp only [hfd, mul_assoc]
    exact (i0.const_mul _).const_mul _

end GeneralLinearForms.Proofs₂.TraceExponentialLinearForm
