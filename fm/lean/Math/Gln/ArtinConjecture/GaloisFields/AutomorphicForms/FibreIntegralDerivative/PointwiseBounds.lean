import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.VectorNormBounds
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex MeasureTheory
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem facts (s : ℂ) {PK M m : ℕ} (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} {c C CΩ0 CΩ1 : ℝ} {L LΩ0 LΩ1 : ℕ}
    (hb : ∀ x' ∈ X.cone,
      ‖iteratedFDeriv ℝ 0 (fun y => kc X s y x') x‖ ≤
        C * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ L ∧
      ‖fderiv ℝ (fun y' => kc X s x y') x'‖ ≤
        C * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * X.sz x' ^ PK * (1 + ‖x'‖) ^ L ∧
      (∀ w σ i j, ‖iteratedFDeriv ℝ 0 (fun y => X.du y x' 1 w σ i j) x‖ ≤ C * (1 + ‖x'‖) * ‖w‖) ∧
      ∀ b b', ‖iteratedFDeriv ℝ 0 (fun y => X.Q y x' 1 b b') x‖ ≤ C * X.sz x' ^ PK ∧
        ‖fderiv ℝ (fun y' => X.Q x y' 1 b b') x'‖ ≤ C * X.sz x' ^ PK)
    (hΩ0 : ∀ x' ∈ X.cone, ‖iteratedFDeriv ℝ 0 (fun y => Ω a (y, x')) x‖ ≤ CΩ0 * X.sz x' ^ M * (1 + ‖x'‖) ^ LΩ0)
    (hΩ1 : ∀ x' ∈ X.cone, ‖iteratedFDeriv ℝ 1 (Ω a) (x, x')‖ ≤ CΩ1 * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ LΩ1)
    {x' : X.H} (hx' : x' ∈ X.cone) :
      ‖kc X s x x'‖ ≤ max C 0 * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * (1 + ‖x'‖) ^ L ∧
      ‖fderiv ℝ (fun y' => kc X s x y') x'‖ ≤
        max C 0 * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * X.sz x' ^ PK * (1 + ‖x'‖) ^ L ∧
      (∀ w σ i j, ‖X.du x x' 1 w σ i j‖ ≤ max C 0 * (1 + ‖x'‖) * ‖w‖) ∧
      (∀ b b', ‖X.Q x x' 1 b b'‖ ≤ max C 0 * X.sz x' ^ PK) ∧
      (∀ b b', ‖fderiv ℝ (fun y' => X.Q x y' 1 b b') x'‖ ≤ max C 0 * X.sz x' ^ PK) ∧
      ‖Ω a (x, x')‖ ≤ (max CΩ0 0 + max CΩ1 0) * X.sz x' ^ M * (1 + ‖x'‖) ^ LΩ0 ∧
      ‖iteratedFDeriv ℝ 1 (Ω a) (x, x')‖ ≤ (max CΩ0 0 + max CΩ1 0) * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ LΩ1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hb x' hx'
  have hω0 : 0 ≤ X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) :=
    mul_nonneg (Real.rpow_nonneg (coneDeterminant_pos X hx').le _) (Real.exp_pos _).le
  have hρ0 : 0 ≤ (1 + ‖x'‖) := by positivity
  have hS0 : 0 ≤ X.sz x' := zero_le_one.trans (one_le_sz' X x')
  have hCC : C ≤ max C 0 := le_max_left _ _
  have hC1 : CΩ0 ≤ max CΩ0 0 + max CΩ1 0 := (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
  have hC2 : CΩ1 ≤ max CΩ0 0 + max CΩ1 0 := (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))
  rw [norm_iteratedFDeriv_zero] at h1
  refine ⟨?_, ?_, fun w σ i j => ?_, fun b b' => ?_, fun b b' => ?_, ?_, ?_⟩
  · calc _ ≤ _ := h1
      _ = C * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * (1 + ‖x'‖) ^ L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hω0) (pow_nonneg hρ0 _)
  · calc _ ≤ _ := h2
      _ = C * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * X.sz x' ^ PK * (1 + ‖x'‖) ^ L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCC hω0) (pow_nonneg hS0 _)) (pow_nonneg hρ0 _)
  · have := h3 w σ i j
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hρ0) (norm_nonneg _))
  · have := (h4 b b').1
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hCC (pow_nonneg hS0 _))
  · exact (h4 b b').2.trans (mul_le_mul_of_nonneg_right hCC (pow_nonneg hS0 _))
  · have := hΩ0 x' hx'
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (pow_nonneg hS0 _))
      (pow_nonneg hρ0 _))
  · exact (hΩ1 x' hx').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (pow_nonneg hS0 _))
      (pow_nonneg hρ0 _))

end ArtinGaloisProofs.FiberIntegralDerivative
