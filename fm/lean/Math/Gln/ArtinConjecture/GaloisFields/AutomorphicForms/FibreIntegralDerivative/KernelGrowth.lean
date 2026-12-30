import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.ComponentGrowth
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex MeasureTheory
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable {s : ℂ} {PK : ℕ} {x x' : X.H} {Cp C4 w0 : ℝ} {L : ℕ}

theorem norm_fderiv_kernelForm_snd_le (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (hCp : 0 ≤ Cp) (hC4 : 0 ≤ C4) (hw0 : 0 ≤ w0)
    (k1 : ‖kc X s x x'‖ ≤ Cp * w0 * (1 + ‖x'‖) ^ L)
    (k2 : ‖fderiv ℝ (fun y' => kc X s x y') x'‖ ≤ Cp * w0 * X.sz x' ^ PK * (1 + ‖x'‖) ^ L)
    (k3 : ∀ w σ i j, ‖X.du x x' 1 w σ i j‖ ≤ Cp * (1 + ‖x'‖) * ‖w‖)
    (k4 : ∀ b b', ‖X.Q x x' 1 b b'‖ ≤ Cp * X.sz x' ^ PK)
    (k5 : ∀ b b', ‖fderiv ℝ (fun y' => X.Q x y' 1 b b') x'‖ ≤ Cp * X.sz x' ^ PK)
    (h4 : ∀ (w : X.H × X.H) (σ : X.Φ) (a b' : Fin N), ∃ L : X.H →L[ℝ] ℂ,
      HasFDerivAt (fun y' => X.du x y' 1 w σ a b') L x' ∧ ∀ h, ‖L h‖ ≤ C4 * ‖w‖ * ‖h‖)
    (b c' : X.δ) (h : X.H) (q : Fin (Fintype.card X.ι) → X.H × X.H) :
    ‖fderiv ℝ (kf X s b c') (x, x') (0, h) q‖ ≤
      (((Cp * w0 * (1 + ‖x'‖) ^ L * (Cp * X.sz x' ^ PK)) *
          (Fintype.card X.ι * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
            ((Cp + C4) * (1 + ‖x'‖)) ^ Fintype.card X.ι) +
        ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * ((Cp + C4) * (1 + ‖x'‖)) ^ Fintype.card X.ι *
          (Cp * w0 * (1 + ‖x'‖) ^ L * (Cp * X.sz x' ^ PK) +
            Cp * X.sz x' ^ PK * (Cp * w0 * X.sz x' ^ PK * (1 + ‖x'‖) ^ L))) * ‖h‖) * ∏ k, ‖q k‖ := by
  have hz : (x, x') ∈ X.cone ×ˢ X.cone := ⟨hx, hx'⟩
  have hρ1 : 1 ≤ 1 + ‖x'‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hρ : 0 ≤ 1 + ‖x'‖ := zero_le_one.trans hρ1
  have hS : 0 ≤ X.sz x' ^ PK := pow_nonneg (zero_le_one.trans (one_le_sz' X x')) _
  have hdq : DifferentiableAt ℝ (fun z => kf X s b c' z q) (x, x') :=
    ((kf_diff X s b c' hz).hasFDerivAt.continuousAlternatingMap_apply_const q).differentiableAt
  rw [← fderiv_continuousAlternatingMap_apply_const_apply (kf_diff X s b c' hz), ← pa2 X hdq h]
  refine (norm_fderiv_kernelForm_le X s b c' hx hx' (mul_nonneg hCp hρ) hC4 k3 h4 q h).trans ?_
  obtain ⟨hkcd, hQd⟩ := differentiableAt_kc_and_Q X s b c' hx hx'
  have hA0 : 0 ≤ Cp * w0 * (1 + ‖x'‖) ^ L := mul_nonneg (mul_nonneg hCp hw0) (pow_nonneg hρ _)
  have hR : Cp * (1 + ‖x'‖) + C4 ≤ (Cp + C4) * (1 + ‖x'‖) := by nlinarith
  have hRd : (Cp * (1 + ‖x'‖) + C4) ^ Fintype.card X.ι ≤ ((Cp + C4) * (1 + ‖x'‖)) ^ Fintype.card X.ι :=
    pow_le_pow_left₀ (by positivity) hR _
  have hkQ : ‖kc X s x x' * X.Q x x' 1 b c'‖ ≤ Cp * w0 * (1 + ‖x'‖) ^ L * (Cp * X.sz x' ^ PK) := by
    rw [norm_mul]; exact mul_le_mul k1 (k4 b c') (norm_nonneg _) hA0
  have hg' : ‖fderiv ℝ (fun y' => kc X s x y' * X.Q x y' 1 b c') x'‖ ≤
      Cp * w0 * (1 + ‖x'‖) ^ L * (Cp * X.sz x' ^ PK) + Cp * X.sz x' ^ PK * (Cp * w0 * X.sz x' ^ PK * (1 + ‖x'‖) ^ L) := by
    have hm : HasFDerivAt (fun y' => kc X s x y' * X.Q x y' 1 b c') _ x' := hkcd.hasFDerivAt.mul hQd.hasFDerivAt
    rw [hm.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]; exact mul_le_mul k1 (k5 b c') (norm_nonneg _) hA0
    · rw [norm_smul]; exact mul_le_mul (k4 b c') k2 (norm_nonneg _) (mul_nonneg hCp hS)
  have hD0 : 0 ≤ ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ := norm_nonneg _
  have hRd0 : 0 ≤ (Cp * (1 + ‖x'‖) + C4) ^ Fintype.card X.ι := by positivity
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (norm_nonneg _))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · exact mul_le_mul hkQ (mul_le_mul_of_nonneg_left hRd (by positivity)) (by positivity)
      (mul_nonneg hA0 (mul_nonneg hCp hS))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hRd hD0) hg' (norm_nonneg _) (by positivity)

end ArtinGaloisProofs.FiberIntegralDerivative
