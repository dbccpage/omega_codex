import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionDerivatives.ExponentialAction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (V U uv vl ex ex_deriv ex_zero U_open mem_U mulL mulL_apply)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem psi_meas (ν : Measure (V 𝕜 n)) {ψ : V 𝕜 n → ℂ} (hψ : ContinuousOn ψ (U 𝕜 n)) (h0 : ∀ m ∉ U 𝕜 n, ψ m = 0) : AEStronglyMeasurable ψ ν := by
  have h1 := hψ.aestronglyMeasurable (μ := ν) U_open.measurableSet
  have h2 := (aestronglyMeasurable_indicator_iff U_open.measurableSet).2 h1
  have e : Set.indicator (U 𝕜 n) ψ = ψ := by
    funext m
    by_cases hm : m ∈ U 𝕜 n
    · simp [hm]
    · simp [hm, h0 m hm]
  rwa [e] at h2

theorem bd_int (ν : Measure (V 𝕜 n)) [IsFiniteMeasureOnCompacts ν] {ψ : V 𝕜 n → ℂ} (hψ : ContinuousOn ψ (U 𝕜 n)) {K : Set (V 𝕜 n)} (hK : IsCompact K) (hU : K ⊆ U 𝕜 n) (C : ℝ) :
    Integrable (K.indicator fun m => C * ‖ψ m‖) ν := by
  rw [integrable_indicator_iff hK.measurableSet]
  exact (continuousOn_const.mul (hψ.mono hU).norm).integrableOn_compact hK

theorem bound (X : Matrix (Fin n) (Fin n) 𝕜) {θ ψ : V 𝕜 n → ℂ} {K : Set (V 𝕜 n)} {C : ℝ} (hz : ∀ y ∉ K, θ y = 0) (hC : ∀ y, ‖θ y‖ ≤ C) {t : ℝ} (ht : |t| ≤ 1) (m : V 𝕜 n) :
    ‖θ (ac X t m) * ψ m‖ ≤ (ExponentialOrbitSet X K).indicator (fun m => C * ‖ψ m‖) m := by
  by_cases hm : m ∈ ExponentialOrbitSet X K
  · rw [Set.indicator_of_mem hm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hm, hz _ fun h => hm (mem_KK_of_ac_mem X ht h)]
    simp

theorem bdd_of {θ : V 𝕜 n → ℂ} {K : Set (V 𝕜 n)} (hK : IsCompact K) (hθ : Continuous θ) (hz : ∀ y ∉ K, θ y = 0) : ∃ C, ∀ y, ‖θ y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hθ.continuousOn
  refine ⟨max C 0, fun y => ?_⟩
  by_cases hy : y ∈ K
  · exact (hC y hy).trans (le_max_left _ _)
  · rw [hz y hy]; simp

theorem ac_c (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : Continuous fun m : V 𝕜 n => ac X t m :=
  (ac_cont X).comp (continuous_const.prodMk continuous_id)

theorem th_int (ν : Measure (V 𝕜 n)) [IsFiniteMeasureOnCompacts ν] (X : Matrix (Fin n) (Fin n) 𝕜) {θ ψ : V 𝕜 n → ℂ} {K : Set (V 𝕜 n)} (hK : IsCompact K) (hU : K ⊆ U 𝕜 n)
    (hθ : Continuous θ) (hz : ∀ y ∉ K, θ y = 0) (hψ : ContinuousOn ψ (U 𝕜 n)) (h0 : ∀ m ∉ U 𝕜 n, ψ m = 0) {t : ℝ} (ht : |t| ≤ 1) :
    Integrable (fun m => θ (ac X t m) * ψ m) ν := by
  obtain ⟨C, hC⟩ := bdd_of hK hθ hz
  exact (bd_int ν hψ (isCompact_exponentialOrbitSet X hK) (KK_subset_U X hU) C).mono' ((hθ.comp (ac_c X t)).aestronglyMeasurable.mul (psi_meas ν hψ h0))
    (ae_of_all _ fun m => bound X hz hC ht m)

theorem der (ν : Measure (V 𝕜 n)) [IsFiniteMeasureOnCompacts ν] (X : Matrix (Fin n) (Fin n) 𝕜) {φ ψ : V 𝕜 n → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U 𝕜 n) (hψ : ContinuousOn ψ (U 𝕜 n)) (h0 : ∀ m ∉ U 𝕜 n, ψ m = 0) :
    HasDerivAt (fun t : ℝ => ∫ m, φ (ac X t m) * ψ m ∂ν) (∫ m, fderiv ℝ φ m (uv (X * Matrix.of m)) * ψ m ∂ν) 0 := by
  set θ : V 𝕜 n → ℂ := fun y => fderiv ℝ φ y (uv (X * Matrix.of y)) with hθd
  have hl : (fun y : V 𝕜 n => uv (X * Matrix.of y)) = mulL X 1 := by
    funext y; rw [mulL_apply, Matrix.mul_one]
  have hθ : Continuous θ := by
    have h2 : Continuous fun y : V 𝕜 n => uv (X * Matrix.of y) := by rw [hl]; exact (mulL X 1).continuous
    exact (hφ.continuous_fderiv (by simp)).clm_apply h2
  have hz : ∀ y ∉ tsupport φ, θ y = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by
      by_contra h
      exact hy (support_fderiv_subset ℝ h)
    simp [hθd, this]
  have hzφ : ∀ y ∉ tsupport φ, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  obtain ⟨C, hC⟩ := bdd_of hc hθ hz
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (s := Metric.ball (0 : ℝ) 1) (x₀ := (0 : ℝ)) (F := fun t m => φ (ac X t m) * ψ m)
    (F' := fun t m => θ (ac X t m) * ψ m) (bound := (ExponentialOrbitSet X (tsupport φ)).indicator fun m => C * ‖ψ m‖) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (hφ.continuous.comp (ac_c X t)).aestronglyMeasurable.mul (psi_meas ν hψ h0))
    (th_int ν X hc hs hφ.continuous hzφ hψ h0 (by simp))
    ((hθ.comp (ac_c X 0)).aestronglyMeasurable.mul (psi_meas ν hψ h0))
    (ae_of_all _ fun m t ht => bound X hz hC (by simpa using (Metric.mem_ball.1 ht).le) m)
    (bd_int ν hψ (isCompact_exponentialOrbitSet X hc) (KK_subset_U X hs) C)
    (ae_of_all _ fun m t _ => (((hφ.differentiable (by simp)) (ac X t m)).hasFDerivAt.comp_hasDerivAt t (ac_der X t m)).mul_const (ψ m))).2
  simpa only [ac_zero] using key

end GeneralLinearForms.Proofs₂.ConvolutionDerivatives
