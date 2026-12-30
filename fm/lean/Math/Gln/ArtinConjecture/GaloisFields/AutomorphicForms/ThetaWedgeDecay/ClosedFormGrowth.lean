import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaWedgeDecay.ThetaDecay
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizDecay
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy ArtinGaloisProofs.OmegaIntegrability ArtinGalois.ThetaKernelLeibniz
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)


lemma mul_fd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ} {y0 : E}
    (hf : DifferentiableAt ℝ f y0) (hg : DifferentiableAt ℝ g y0) :
    ‖fderiv ℝ (fun y => f y * g y) y0‖ ≤ ‖f y0‖ * ‖fderiv ℝ g y0‖ + ‖g y0‖ * ‖fderiv ℝ f y0‖ := by
  rw [show (fun y => f y * g y) = f * g from rfl, fderiv_mul hf hg]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_smul_le _ _)
    (ContinuousLinearMap.opNorm_smul_le _ _))

theorem etaDec {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (a' : FiniteAdelicGeneralLinear₂ K N) {C : Set X.H} (hC : IsCompact C)
    (hCc : C ⊆ X.cone) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ C, ∀ r : ℝ, 0 < r → ∀ (v : Fin X.q → X.H) (t : X.δ),
      ‖η (r • y) a' v t‖ ≤ c * (max 1 r⁻¹) ^ (X.q + 1) * ∏ i, ‖v i‖ ∧
      DifferentiableAt ℝ (fun y' => η y' a' v t) (r • y) ∧
      ‖fderiv ℝ (fun y' => η y' a' v t) (r • y)‖ ≤ c * (max 1 r⁻¹) ^ (X.q + 1) * ∏ i, ‖v i‖ := by
  have hsm := hη.smooth a'
  obtain ⟨B, hB0, hB⟩ := bd_iter (cone_open X) hsm hC hCc 1
  refine ⟨B, hB0, fun y hy r hr v t => ?_⟩
  have hyc := hCc hy
  have hry : r • y ∈ X.cone := smul_cone X hr hyc
  have hv0 : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have ht1 : 1 ≤ max 1 r⁻¹ := le_max_left _ _
  have hrt : r⁻¹ ≤ max 1 r⁻¹ := le_max_right _ _
  have hri : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  have hpow : (r⁻¹) ^ X.q ≤ (max 1 r⁻¹) ^ (X.q + 1) :=
    (pow_le_pow_left₀ hri hrt _).trans (pow_le_pow_right₀ ht1 (Nat.le_succ _))
  have hpow1 : (r⁻¹) ^ X.q * r⁻¹ ≤ (max 1 r⁻¹) ^ (X.q + 1) := by
    rw [← pow_succ]; exact pow_le_pow_left₀ hri hrt _
  have hB1 : ‖η y a'‖ ≤ B := by
    have h := hB y hy 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at h
  have hB2 := hB y hy 1 le_rfl
  rw [norm_iteratedFDeriv_one] at hB2
  have hev : ∀ y' ∈ X.cone, η y' a' v t = (r⁻¹) ^ X.q • η (r⁻¹ • y') a' v t := by
    intro y' hy'
    have h := eta_scale X hη hr (smul_cone X (inv_pos.2 hr) hy') a' v
    rw [smul_inv_smul₀ hr.ne'] at h
    rw [h, Pi.smul_apply]
  have hDη : HasFDerivAt (fun x => η x a') (fderiv ℝ (fun x => η x a') y) (r⁻¹ • r • y) := by
    rw [inv_smul_smul₀ hr.ne']
    exact ((hsm.differentiableOn (by simp)) y hyc).differentiableAt ((cone_open X).mem_nhds hyc) |>.hasFDerivAt
  have h1 : HasFDerivAt (fun y' : X.H => r⁻¹ • y') (r⁻¹ • ContinuousLinearMap.id ℝ X.H) (r • y) :=
    (hasFDerivAt_id _).const_smul r⁻¹
  have hv := hDη.continuousAlternatingMap_apply_const v
  have h2 := hv.comp (r • y) h1
  have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.δ => ℂ) t).hasFDerivAt.comp (r • y) h2
  have h4 := h3.const_smul ((r⁻¹) ^ X.q)
  have heq : (fun y' => η y' a' v t) =ᶠ[nhds (r • y)]
      fun y' => (r⁻¹) ^ X.q • η (r⁻¹ • y') a' v t :=
    Filter.eventuallyEq_of_mem ((cone_open X).mem_nhds hry) hev
  have hF := h4.congr_of_eventuallyEq heq
  refine ⟨?_, hF.differentiableAt, ?_⟩
  · rw [eta_scale X hη hr hyc a' v, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h := (norm_le_pi_norm (η y a' v) t).trans ((η y a').le_opNorm v)
    calc (r⁻¹) ^ X.q * ‖η y a' v t‖ ≤ (r⁻¹) ^ X.q * (B * ∏ i, ‖v i‖) := by
          gcongr; exact h.trans (by gcongr)
      _ ≤ (max 1 r⁻¹) ^ (X.q + 1) * (B * ∏ i, ‖v i‖) := by gcongr
      _ = _ := by ring
  · rw [hF.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have e : ((r⁻¹) ^ X.q • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.δ => ℂ) t).comp
        (((fderiv ℝ (fun x => η x a') y).flipAlternating v).comp (r⁻¹ • ContinuousLinearMap.id ℝ X.H))) h =
        (r⁻¹) ^ X.q • (fderiv ℝ (fun x => η x a') y (r⁻¹ • h)) v t := rfl
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h5 := (norm_le_pi_norm ((fderiv ℝ (fun x => η x a') y (r⁻¹ • h)) v) t).trans
      ((fderiv ℝ (fun x => η x a') y (r⁻¹ • h)).le_opNorm v)
    have h6 := ContinuousLinearMap.le_of_opNorm_le _ hB2 (r⁻¹ • h)
    rw [norm_smul, Real.norm_of_nonneg hri] at h6
    calc (r⁻¹) ^ X.q * ‖(fderiv ℝ (fun x => η x a') y (r⁻¹ • h)) v t‖
        ≤ (r⁻¹) ^ X.q * ((B * (r⁻¹ * ‖h‖)) * ∏ i, ‖v i‖) := by
          gcongr
          refine h5.trans ?_
          gcongr
      _ = ((r⁻¹) ^ X.q * r⁻¹) * (B * ∏ i, ‖v i‖) * ‖h‖ := by ring
      _ ≤ (max 1 r⁻¹) ^ (X.q + 1) * (B * ∏ i, ‖v i‖) * ‖h‖ := by gcongr
      _ = _ := by ring

end ArtinGaloisProofs.OmegaLeibnizDecay
