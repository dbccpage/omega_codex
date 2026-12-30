import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.PointwiseBounds
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex MeasureTheory
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem finish {x' : X.H} (hx' : x' ∈ X.cone) {c : ℝ} (hc : 0 < c) (t : ℝ) (P E : ℕ) {K0 Y : ℝ} (hK0 : 0 ≤ K0)
    (hY : Y ≤ K0 * ((X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * (X.sz x' ^ P * (1 + ‖x'‖) ^ E))) :
    Y ≤ (K0 * (E ! * (2 / c) ^ E * Real.exp (c / 2))) * X.sz x' ^ P * X.detProduct₂ x' ^ t *
      Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i) := by
  have hS : 0 ≤ X.sz x' ^ P := pow_nonneg (zero_le_one.trans (one_le_sz' X x')) _
  have h2 := absorb' X hx' hc E t
  calc Y ≤ K0 * ((X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * (X.sz x' ^ P * (1 + ‖x'‖) ^ E)) := hY
    _ = K0 * X.sz x' ^ P * (X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ E) := by ring
    _ ≤ K0 * X.sz x' ^ P * ((E ! * (2 / c) ^ E * Real.exp (c / 2)) *
        (X.detProduct₂ x' ^ t * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i))) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 hS)
    _ = _ := by ring

variable {s : ℂ} {PK M m : ℕ} (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H} {c Cp Co C4 w0 : ℝ} {L LΩ0 LΩ1 : ℕ}

theorem kfA (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (hCp : 0 ≤ Cp) (hw0 : 0 ≤ w0)
    (k1 : ‖kc X s x x'‖ ≤ Cp * w0 * (1 + ‖x'‖) ^ L)
    (k3 : ∀ w σ i j, ‖X.du x x' 1 w σ i j‖ ≤ Cp * (1 + ‖x'‖) * ‖w‖)
    (k4 : ∀ b b', ‖X.Q x x' 1 b b'‖ ≤ Cp * X.sz x' ^ PK) (b c' : X.δ) (q : Fin (Fintype.card X.ι) → X.H × X.H) :
    ‖kf X s b c' (x, x') q‖ ≤ (Cp * w0 * (1 + ‖x'‖) ^ L * (Cp * X.sz x' ^ PK) *
      ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * (Cp * (1 + ‖x'‖)) ^ Fintype.card X.ι) *
        ∏ k, ‖q k‖ := by
  have hρ : 0 ≤ 1 + ‖x'‖ := by positivity
  have hU := norm_fderiv_coordinateMap_le X hx (mul_nonneg hCp hρ) k3
  refine (kf_bd X s b c' (x, x') q).trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  rw [Psi_U X s b c' (z := (x, x')) ⟨hx, hx'⟩, norm_mul]
  have hA0 : 0 ≤ Cp * w0 * (1 + ‖x'‖) ^ L := mul_nonneg (mul_nonneg hCp hw0) (pow_nonneg hρ _)
  have hkQ : ‖kc X s x x'‖ * ‖X.Q x x' 1 b c'‖ ≤ Cp * w0 * (1 + ‖x'‖) ^ L * (Cp * X.sz x' ^ PK) :=
    mul_le_mul k1 (k4 b c') (norm_nonneg _) hA0
  have hpow : ‖fderiv ℝ (U X) (x, x')‖ ^ Fintype.card X.ι ≤ (Cp * (1 + ‖x'‖)) ^ Fintype.card X.ι :=
    pow_le_pow_left₀ (norm_nonneg _) hU _
  exact mul_le_mul (mul_le_mul_of_nonneg_right hkQ (norm_nonneg _)) hpow (by positivity)
    (mul_nonneg (mul_nonneg hA0 (mul_nonneg hCp (pow_nonneg (zero_le_one.trans (one_le_sz' X x')) _)))
      (norm_nonneg _))

theorem gfB (b : X.δ) (hx' : x' ∈ X.cone) (o0 : ‖Ω a (x, x')‖ ≤ Co * X.sz x' ^ M * (1 + ‖x'‖) ^ LΩ0) (c' : X.δ)
    (q : Fin m → X.H × X.H) : ‖gf X Ω a c' (x, x') q‖ ≤ (Co * X.sz x' ^ M * (1 + ‖x'‖) ^ LΩ0) * ∏ k, ‖q k‖ :=
  (norm_gf_le_norm_mul_prod X Ω a c' (x, x') q).trans (mul_le_mul_of_nonneg_right o0 (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem norm_gf_extDeriv_le (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    (o1 : ‖iteratedFDeriv ℝ 1 (Ω a) (x, x')‖ ≤ Co * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ LΩ1) (c' : X.δ)
    (q : Fin (m + 1) → X.H × X.H) :
    ‖gf X (dΩ X Ω) a c' (x, x') q‖ ≤ ((m + 1) * (Co * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ LΩ1)) * ∏ k, ‖q k‖ := by
  have hd : DifferentiableAt ℝ (Ω a) (x, x') :=
    (hΩ.contDiffAt ((C2_open X).mem_nhds ⟨hx, hx'⟩)).differentiableAt (by simp)
  rw [formComponent_apply]
  refine (norm_le_pi_norm _ c').trans ?_
  simp only [dΩ]
  exact ext_bd (Ω a) hd (fun h => (fd_bd X Ω a hd h).trans (mul_le_mul_of_nonneg_right o1 (norm_nonneg _))) q

theorem norm_fderiv_formComponent_snd_le (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    (o1 : ‖iteratedFDeriv ℝ 1 (Ω a) (x, x')‖ ≤ Co * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ LΩ1) (c' : X.δ) (h : X.H)
    (q : Fin m → X.H × X.H) :
    ‖fderiv ℝ (gf X Ω a c') (x, x') (0, h) q‖ ≤ (Co * X.sz x' ^ (M + 1) * (1 + ‖x'‖) ^ LΩ1 * ‖h‖) * ∏ k, ‖q k‖ := by
  have hd : DifferentiableAt ℝ (Ω a) (x, x') :=
    (hΩ.contDiffAt ((C2_open X).mem_nhds ⟨hx, hx'⟩)).differentiableAt (by simp)
  refine (norm_fderiv_formComponent_le X Ω a c' hd (differentiableAt_gf X Ω a hΩ c' ⟨hx, hx'⟩) (0, h) q).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hn : ‖((0 : X.H), h)‖ = ‖h‖ := by simp [Prod.norm_def]
  rw [hn]
  exact mul_le_mul_of_nonneg_right o1 (norm_nonneg _)

end ArtinGaloisProofs.FiberIntegralDerivative
