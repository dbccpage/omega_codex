import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.MeanZeroConvolution

open Filter Complex MeasureTheory Set
open scoped Classical ENNReal Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateZetaIntegralBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.TateConditionalConvergence

variable {𝕜 : Type} [RCLike 𝕜]

def LL (𝕜 : Type) [RCLike 𝕜] : 𝕜 →L[ℝ] 𝕜 →L[ℝ] ℝ :=
  (-(dd 𝕜 : ℝ)) • ((ContinuousLinearMap.compL ℝ 𝕜 𝕜 ℝ (RCLike.reCLM (K := 𝕜))) ∘L (ContinuousLinearMap.mul ℝ 𝕜))

lemma fourierBilinearForm_apply (x y : 𝕜) : LL 𝕜 x y = -(dd 𝕜 : ℝ) * RCLike.re (x * y) := by
  simp [LL]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma F1_eq (μ : Measure 𝕜) (f : 𝕜 → ℂ) (w : 𝕜) : VectorFourier.fourierIntegral 𝐞 μ (LL 𝕜).toLinearMap₁₂ f w = F1 μ f w := by
  unfold VectorFourier.fourierIntegral F1
  congr 1
  funext v
  have : (LL 𝕜).toLinearMap₁₂ v w = LL 𝕜 v w := rfl
  rw [this, fourierBilinearForm_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm, ek]
  congr 2
  push_cast; ring

lemma iteratedFDeriv_eq_zero_of_two_lt_norm {ψ : 𝕜 → ℂ} (h2 : ∀ t, 2 < ‖t‖ → ψ t = 0) (j : ℕ) (t : 𝕜) (ht : 2 < ‖t‖) : iteratedFDeriv ℝ j ψ t = 0 := by
  by_contra h
  have h1 : t ∈ tsupport ψ := support_iteratedFDeriv_subset j h
  have h3 : tsupport ψ ⊆ Metric.closedBall 0 2 := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra hc
    exact hx (h2 x (by simpa using hc))
  have := h3 h1
  simp at this
  linarith

lemma dec (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (n : ℕ) (ψ : 𝕜 → ℂ) (B : ℝ) (hψ : IsSmoothCompactlySupported ψ) (h2 : ∀ t, 2 < ‖t‖ → ψ t = 0)
    (hB : ∀ j ≤ n, ∀ t, ‖iteratedFDeriv ℝ j ψ t‖ ≤ B) (w : 𝕜) :
    ‖w‖ ^ n * ‖F1 μ ψ w‖ ≤ (2 ^ n * (n + 1) * μ.real (Metric.closedBall 0 2)) * B := by
  have hI : ∀ (k m : ℕ), (k : ℕ∞) ≤ (0 : ℕ∞) → (m : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ m ψ v‖) μ := by
    intro k m _ _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_norm.pow k).mul (hψ.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    · exact ((hψ.2.iteratedFDeriv m).norm).mul_left
  have H := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (LL 𝕜) (μ := μ) (K := 0) (N := ⊤) hψ.1 hI (k := 0) (n := n) le_rfl le_top
    ((starRingEnd 𝕜) w) w
  have e1 : |LL 𝕜 ((starRingEnd 𝕜) w) w| = dd 𝕜 * ‖w‖ ^ 2 := by
    rw [fourierBilinearForm_apply, RCLike.conj_mul, abs_mul, abs_neg]
    have : RCLike.re ((‖w‖ : 𝕜) ^ 2) = ‖w‖ ^ 2 := by rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [this, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have e2 : (VectorFourier.fourierIntegral 𝐞 μ (LL 𝕜).toLinearMap₁₂ ψ) = F1 μ ψ := funext (F1_eq μ ψ)
  rw [e1, e2, norm_iteratedFDeriv_zero, RCLike.norm_conj] at H
  set X := ‖F1 μ ψ w‖
  have hS : ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1), ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 ψ v‖ ∂μ
      ≤ (n + 1) * (μ.real (Metric.closedBall 0 2) * B) := by
    have : ∀ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1), ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 ψ v‖ ∂μ ≤ μ.real (Metric.closedBall 0 2) * B := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have hp1 : p.1 = 0 := by omega
      have hc : ∫ v, (Metric.closedBall (0 : 𝕜) 2).indicator (fun _ => B) v ∂μ = μ.real (Metric.closedBall 0 2) * B := by
        rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul]
      rw [← hc]
      refine integral_mono_of_nonneg (Eventually.of_forall fun v => by positivity) ?_ (Eventually.of_forall fun v => ?_)
      · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
          (integrableOn_const (by exact (isCompact_closedBall (0 : 𝕜) 2).measure_lt_top.ne))
      · simp only [hp1, pow_zero, one_mul]
        by_cases hv : v ∈ Metric.closedBall (0 : 𝕜) 2
        · rw [indicator_of_mem hv]; exact hB _ (by omega) v
        · rw [indicator_of_notMem hv, iteratedFDeriv_eq_zero_of_two_lt_norm h2 _ v (by simpa using hv)]; simp
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    simp
  have hd : (1 : ℝ) ≤ dd 𝕜 := by exact_mod_cast (dpos (𝕜 := 𝕜))
  have hX : 0 ≤ X := norm_nonneg _
  have H2 : ‖w‖ ^ n * (‖w‖ ^ n * X) ≤ ‖w‖ ^ n * ((2 ^ n * (n + 1) * μ.real (Metric.closedBall 0 2)) * B) := by
    calc ‖w‖ ^ n * (‖w‖ ^ n * X) = (1 * ‖w‖ ^ 2) ^ n * X := by ring
      _ ≤ (dd 𝕜 * ‖w‖ ^ 2) ^ n * X := by gcongr
      _ ≤ _ := H
      _ ≤ ‖w‖ ^ n * (2 * Real.pi * ‖LL 𝕜‖) ^ 0 * (2 * (0 : ℕ) + 2) ^ n * ((n + 1) * (μ.real (Metric.closedBall 0 2) * B)) := by gcongr
      _ = _ := by simp; ring
  rcases (pow_nonneg (norm_nonneg w) n).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
    positivity
  · exact le_of_mul_le_mul_left H2 h0

end GeneralLinearForms.Proofs₂.TateZetaIntegralBound
