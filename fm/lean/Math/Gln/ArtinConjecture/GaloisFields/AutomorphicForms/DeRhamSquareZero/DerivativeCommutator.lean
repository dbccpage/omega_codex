import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.RightDerivativeSmoothness
set_option autoImplicit false
noncomputable section
open Filter Topology NormedSpace

namespace ArtinGaloisProofs.DerivationBracketCommutator

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem key_eq (Ψ : 𝔸 → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) {X : Type} (Φ : X → 𝔸 → ℂ)
    (act : X → 𝔸 → X) (x : X)
    (hc : ∀ᶠ p : 𝔸 × 𝔸 in 𝓝 (0, 0), Φ (act x p.1) p.2 = Ψ (lg (exp p.1 * exp p.2))) (W : 𝔸) :
    (fun A => fderiv ℝ (Φ (act x A)) 0 W) =ᶠ[𝓝 0]
      (fun A => fderiv ℝ Ψ A (fderiv ℝ lg (exp A) (exp A * W))) := by
  rw [nhds_prod_eq] at hc
  filter_upwards [hc.curry, eventually_differentiableAt_lg_exp, eventually_lg_exp_eq] with A hA hd hl
  show fderiv ℝ (Φ (act x A)) 0 W = _
  rw [Filter.EventuallyEq.fderiv_eq hA]
  have h1 := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).const_mul (exp A)
  have h2 : HasFDerivAt lg (fderiv ℝ lg (exp A * exp (0 : 𝔸))) (exp A * exp (0 : 𝔸)) := by
    rw [exp_zero, mul_one]; exact hd.hasFDerivAt
  have h3 : HasFDerivAt Ψ (fderiv ℝ Ψ (lg (exp A * exp (0 : 𝔸)))) (lg (exp A * exp (0 : 𝔸))) :=
    (hΨ.differentiable (by norm_num) _).hasFDerivAt
  have h4 : HasFDerivAt (fun B => Ψ (lg (exp A * exp B))) _ 0 := h3.comp (0 : 𝔸) (h2.comp (0 : 𝔸) h1)
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    smul_eq_mul, exp_zero, mul_one, hl]

theorem mixed_eq (Ψ : 𝔸 → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) {X : Type} (Φ : X → 𝔸 → ℂ)
    (act : X → 𝔸 → X) (x : X)
    (hc : ∀ᶠ p : 𝔸 × 𝔸 in 𝓝 (0, 0), Φ (act x p.1) p.2 = Ψ (lg (exp p.1 * exp p.2))) (V V' : 𝔸) :
    fderiv ℝ (fun A => fderiv ℝ (Φ (act x A)) 0 V) 0 V' =
      fderiv ℝ (fderiv ℝ Ψ) 0 V' V + fderiv ℝ Ψ 0 (fderiv ℝ (fderiv ℝ lg) 1 V' V + V' * V) := by
  rw [Filter.EventuallyEq.fderiv_eq (key_eq Ψ hΨ Φ act x hc V)]
  have hΨ2 : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) 0) 0 :=
    ((hΨ.fderiv_right (m := 1) (by norm_cast)).differentiable (by norm_num) 0).hasFDerivAt
  have hl2 : HasFDerivAt (fderiv ℝ lg) (fderiv ℝ (fderiv ℝ lg) (exp (0 : 𝔸))) (exp (0 : 𝔸)) := by
    rw [exp_zero]
    exact ((contDiffAt_lg_one.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)).hasFDerivAt
  have hE := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)
  have hB := hl2.comp (0 : 𝔸) hE
  have hU := hE.mul_const' V
  have hR : HasFDerivAt (fun A => fderiv ℝ Ψ A (fderiv ℝ lg (exp A) (exp A * V))) _ 0 :=
    hΨ2.clm_apply (hB.clm_apply hU)
  rw [hR.fderiv]
  simp [exp_zero, fderiv_lg_one]
  ring

theorem fderiv_commutator_eq_fderiv_bracket {X : Type} (Φ : X → 𝔸 → ℂ) (act : X → 𝔸 → X)
    (hΦ : ∀ y, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Φ y))
    (hact : ∀ x A₀, ∀ᶠ p : 𝔸 × 𝔸 in 𝓝 (A₀, 0),
      Φ (act x p.1) p.2 = Φ (act x A₀) (lg (exp (-A₀) * exp p.1 * exp p.2)))
    (x : X) (V V' : 𝔸) :
    fderiv ℝ (fun A => fderiv ℝ (Φ (act x A)) 0 V) 0 V' - fderiv ℝ (fun A => fderiv ℝ (Φ (act x A)) 0 V') 0 V
      = fderiv ℝ (Φ (act x 0)) 0 (V' * V - V * V') := by
  have hc : ∀ᶠ p : 𝔸 × 𝔸 in 𝓝 (0, 0), Φ (act x p.1) p.2 = Φ (act x 0) (lg (exp p.1 * exp p.2)) := by
    filter_upwards [hact x 0] with p hp
    rw [hp, neg_zero, exp_zero, one_mul]
  have hΨ := hΦ (act x 0)
  rw [mixed_eq _ hΨ Φ act x hc V V', mixed_eq _ hΨ Φ act x hc V' V]
  have hs1 := (hΨ.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) V' V
  have hs2 := (contDiffAt_lg_one (𝔸 := 𝔸)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) V' V
  rw [hs1, hs2, add_sub_add_left_eq_sub, ← map_sub, add_sub_add_left_eq_sub]

end ArtinGaloisProofs.DerivationBracketCommutator
