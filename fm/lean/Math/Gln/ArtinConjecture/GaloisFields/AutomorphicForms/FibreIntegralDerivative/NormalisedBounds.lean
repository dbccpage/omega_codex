import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.DivergenceIdentity
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex MeasureTheory
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable {s : ℂ} {PK M m : ℕ} (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H} {Cp Co C4 w0 : ℝ} {L LΩ0 LΩ1 : ℕ}

theorem normalised_factor_bounds (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    (hCp : 0 ≤ Cp) (hCo : 0 ≤ Co) (hC4 : 0 ≤ C4) (hw0 : 0 ≤ w0)
    (k1 : ‖kc X s x x'‖ ≤ Cp * w0 * (1 + ‖x'‖) ^ L)
    (k2 : ‖fderiv ℝ (fun y' => kc X s x y') x'‖ ≤ Cp * w0 * X.sz x' ^ PK * (1 + ‖x'‖) ^ L)
    (k3 : ∀ w σ i j, ‖X.du x x' 1 w σ i j‖ ≤ Cp * (1 + ‖x'‖) * ‖w‖)
    (k4 : ∀ b b', ‖X.Q x x' 1 b b'‖ ≤ Cp * X.sz x' ^ PK)
    (k5 : ∀ b b', ‖fderiv ℝ (fun y' => X.Q x y' 1 b b') x'‖ ≤ Cp * X.sz x' ^ PK)
    (o0 : ‖Ω a (x, x')‖ ≤ Co * X.sz x' ^ M * (1 + ‖x'‖) ^ LΩ0)
    (o1 : ‖iteratedFDeriv ℝ 1 (Ω a) (x, x')‖ ≤ Co * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ LΩ1)
    (h4 : ∀ (w : X.H × X.H) (σ : X.Φ) (a b' : Fin N), ∃ L : X.H →L[ℝ] ℂ,
      HasFDerivAt (fun y' => X.du x y' 1 w σ a b') L x' ∧ ∀ h, ‖L h‖ ≤ C4 * ‖w‖ * ‖h‖) (b : X.δ) :
    (∀ c q, ‖kf X s b c (x, x') q‖ ≤ (Cp ^ (Fintype.card X.ι + 2) *
        ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * w0 * X.sz x' ^ (2 * PK) *
        (1 + ‖x'‖) ^ (L + Fintype.card X.ι)) * ∏ k, ‖q k‖) ∧
    (∀ h c q, ‖fderiv ℝ (kf X s b c) (x, x') (0, h) q‖ ≤ ((Cp ^ 2 * (Fintype.card X.ι *
        ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * (Cp + C4) ^ Fintype.card X.ι) +
        ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * (Cp + C4) ^ Fintype.card X.ι * (2 * Cp ^ 2)) *
        w0 * X.sz x' ^ (2 * PK) * (1 + ‖x'‖) ^ (L + Fintype.card X.ι) * ‖h‖) * ∏ k, ‖q k‖) ∧
    (∀ c q, ‖gf X Ω a c (x, x') q‖ ≤ (Co * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ (LΩ0 + LΩ1)) * ∏ k, ‖q k‖) ∧
    (∀ h c q, ‖fderiv ℝ (gf X Ω a c) (x, x') (0, h) q‖ ≤
        (Co * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ (LΩ0 + LΩ1) * ‖h‖) * ∏ k, ‖q k‖) ∧
    (∀ c q, ‖gf X (dΩ X Ω) a c (x, x') q‖ ≤
        ((m + 1) * Co * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ (LΩ0 + LΩ1)) * ∏ k, ‖q k‖) := by
  have hρ1 : 1 ≤ 1 + ‖x'‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hρ : 0 ≤ 1 + ‖x'‖ := zero_le_one.trans hρ1
  have hS1 : 1 ≤ X.sz x' := one_le_sz' X x'
  have hS : 0 ≤ X.sz x' := zero_le_one.trans hS1
  have hD0 : 0 ≤ ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ := norm_nonneg _
  have hPK : X.sz x' ^ PK ≤ X.sz x' ^ (2 * PK) := pow_le_pow_right₀ hS1 (by omega)
  have hM : X.sz x' ^ M ≤ X.sz x' ^ (M + 1) := pow_le_pow_right₀ hS1 (by omega)
  have hL0 : (1 + ‖x'‖) ^ LΩ0 ≤ (1 + ‖x'‖) ^ (LΩ0 + LΩ1) := pow_le_pow_right₀ hρ1 (by omega)
  have hL1 : (1 + ‖x'‖) ^ LΩ1 ≤ (1 + ‖x'‖) ^ (LΩ0 + LΩ1) := pow_le_pow_right₀ hρ1 (by omega)
  have hpr : ∀ {n : ℕ} (q : Fin n → X.H × X.H), 0 ≤ ∏ k, ‖q k‖ := fun q => Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine ⟨fun c q => ?_, fun h c q => ?_, fun c q => ?_, fun h c q => ?_, fun c q => ?_⟩
  · refine (kfA X hx hx' hCp hw0 k1 k3 k4 b c q).trans (mul_le_mul_of_nonneg_right ?_ (hpr q))
    calc Cp * w0 * (1 + ‖x'‖) ^ L * (Cp * X.sz x' ^ PK) *
          ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * (Cp * (1 + ‖x'‖)) ^ Fintype.card X.ι
        = (Cp ^ (Fintype.card X.ι + 2) * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * w0) *
            X.sz x' ^ PK * (1 + ‖x'‖) ^ (L + Fintype.card X.ι) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPK (by positivity)) (pow_nonneg hρ _)
  · refine (norm_fderiv_kernelForm_snd_le X hx hx' hCp hC4 hw0 k1 k2 k3 k4 k5 h4 b c h q).trans (mul_le_mul_of_nonneg_right ?_ (hpr q))
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have e1 : Cp * w0 * (1 + ‖x'‖) ^ L * (Cp * X.sz x' ^ PK) *
          (Fintype.card X.ι * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
            ((Cp + C4) * (1 + ‖x'‖)) ^ Fintype.card X.ι) +
        ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * ((Cp + C4) * (1 + ‖x'‖)) ^ Fintype.card X.ι *
          (Cp * w0 * (1 + ‖x'‖) ^ L * (Cp * X.sz x' ^ PK) +
            Cp * X.sz x' ^ PK * (Cp * w0 * X.sz x' ^ PK * (1 + ‖x'‖) ^ L)) =
        (Cp ^ 2 * (Fintype.card X.ι * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
          (Cp + C4) ^ Fintype.card X.ι) * w0 * (1 + ‖x'‖) ^ (L + Fintype.card X.ι)) * X.sz x' ^ PK +
        (‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * (Cp + C4) ^ Fintype.card X.ι * Cp ^ 2 * w0 *
          (1 + ‖x'‖) ^ (L + Fintype.card X.ι)) * (X.sz x' ^ PK + X.sz x' ^ PK * X.sz x' ^ PK) := by
      rw [mul_pow]; ring
    have hsq : X.sz x' ^ PK * X.sz x' ^ PK = X.sz x' ^ (2 * PK) := by rw [← pow_add]; ring_nf
    rw [e1, hsq]
    have hc1 : 0 ≤ Cp ^ 2 * (Fintype.card X.ι * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
          (Cp + C4) ^ Fintype.card X.ι) * w0 * (1 + ‖x'‖) ^ (L + Fintype.card X.ι) := by positivity
    have hc2 : 0 ≤ ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * (Cp + C4) ^ Fintype.card X.ι * Cp ^ 2 * w0 *
          (1 + ‖x'‖) ^ (L + Fintype.card X.ι) := by positivity
    calc _ ≤ (Cp ^ 2 * (Fintype.card X.ι * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
          (Cp + C4) ^ Fintype.card X.ι) * w0 * (1 + ‖x'‖) ^ (L + Fintype.card X.ι)) * X.sz x' ^ (2 * PK) +
        (‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * (Cp + C4) ^ Fintype.card X.ι * Cp ^ 2 * w0 *
          (1 + ‖x'‖) ^ (L + Fintype.card X.ι)) * (X.sz x' ^ (2 * PK) + X.sz x' ^ (2 * PK)) := by
          gcongr
      _ = _ := by ring
  · exact (gfB X Ω a b hx' o0 c q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hM hCo) hL0 (pow_nonneg hρ _) (by positivity)) (hpr q))
  · refine (norm_fderiv_formComponent_snd_le X Ω a hΩ hx hx' o1 c h q).trans (mul_le_mul_of_nonneg_right ?_ (hpr q))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 (by positivity)) (norm_nonneg _)
  · refine (norm_gf_extDeriv_le X Ω a hΩ hx hx' o1 c q).trans (mul_le_mul_of_nonneg_right ?_ (hpr q))
    calc ((m : ℝ) + 1) * (Co * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ LΩ1)
        = ((m + 1) * Co * X.sz x' ^ (M + 1)) * (1 + ‖x'‖) ^ LΩ1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL1 (by positivity)

end ArtinGaloisProofs.FiberIntegralDerivative
