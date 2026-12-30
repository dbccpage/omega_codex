import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.LinearExponentBound
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

theorem one_le_inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

theorem norm_ofReal_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) :
    ‖Complex.ofRealCLM.comp L‖ = ‖L‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖Complex.ofRealCLM.comp L‖ ≤ ‖Complex.ofRealCLM‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖L‖ := by rw [Complex.ofRealCLM_norm, one_mul]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have := (Complex.ofRealCLM.comp L).le_opNorm v
    simpa using this

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem norm_det_hm_eq_re {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) : ‖(hm (x σ)).det‖ = (hm (x σ)).det.re := by
  have h := (hx σ).det_pos
  obtain ⟨hre, him⟩ := Complex.lt_def.1 h
  have e : (hm (x σ)).det = (((hm (x σ)).det.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp at him ⊢; linarith)
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by simpa using hre.le)]
  simp

theorem norm_inv_prod_det_eq_inv_dete {x : X.H} (hx : x ∈ X.cone) : ‖(∏ σ : X.Φ, (hm (x σ)).det)⁻¹‖ = (X.detProduct₂ x)⁻¹ := by
  rw [norm_inv, norm_prod, dete_eq_prod_det_re]
  congr 1
  exact Finset.prod_congr rfl fun σ _ => norm_det_hm_eq_re X hx σ

theorem coneKernel_bd2 (s : ℂ) {Dd : ℕ} (hDd : EvP X (ArtinGaloisProofs.GindikinIntegralSplit.detPolynomial N) Dd) {B₀ : Set X.H} (hB : IsCompact B₀)
    (hBc : B₀ ⊆ X.cone) {c C0 : ℝ} (hC0 : 0 ≤ C0)
    (h0 : ∀ y ∈ B₀, ∀ x' ∈ X.cone, ‖ArtinGalois.ConeSegmentHomotopy.kc X s y x'‖ ≤ C0 * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B₀, ∀ x' ∈ X.cone,
      ‖fderiv ℝ (fun y' => ArtinGalois.ConeSegmentHomotopy.kc X s x y') x'‖ ≤ C * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) *
        X.sz x' ^ (N * Fintype.card X.Φ) * (1 + ‖x'‖) ^ (∑ _σ : X.Φ, Dd + 1) := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  obtain ⟨Cd, hCd, bd⟩ := norm_fderiv_dete_le_one_add_norm_pow X hDd hB hBc
  obtain ⟨CT, hCT, bT⟩ := tT_fd X hB hBc
  set F : ℝ := (N.factorial : ℝ) ^ Fintype.card X.Φ
  have hF : 0 ≤ F := by positivity
  refine ⟨C0 * (‖s‖ * F * Cd + CT), by positivity, fun x hx x' hx' => ?_⟩
  have hxc := hBc hx
  have hdp := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx'
  set T : X.H → ℂ := fun y => ∑ σ, ∑ i, ∑ l, hm (y σ) i l * (hm (x σ))⁻¹ l i with hTdef
  set ψ : X.H → ℂ := fun y => s * ((Real.log (X.detProduct₂ y) : ℝ) : ℂ) + (-(s * ((Real.log (X.detProduct₂ x) : ℝ) : ℂ)) - T y)
    with hψdef
  have heq : (fun y' => ArtinGalois.ConeSegmentHomotopy.kc X s x y') =ᶠ[𝓝 x'] (fun y' => cexp (ψ y')) :=
    Filter.eventually_of_mem (hU.mem_nhds hx') (fun y hy => by
      simp only [hψdef, hTdef]; rw [kc_eq_exp_mul_exp_phi X s hxc hy, ← Complex.exp_add]; rfl)
  have hd : HasFDerivAt X.detProduct₂ (fderiv ℝ X.detProduct₂ x') x' :=
    ((contDiff_dete X).differentiable (by simp) x').hasFDerivAt
  have hlog := Complex.ofRealCLM.hasFDerivAt.comp x' (hd.log hdp.ne')
  have hTc : ContDiff ℝ ∞ T := ContDiff.sum fun σ _ => ContDiff.sum fun i _ => ContDiff.sum fun l _ =>
    (contDiff_hm_apply X σ i l).mul contDiff_const
  have hTd : DifferentiableAt ℝ T x' := hTc.differentiable (by simp) x'
  have hψ := (hlog.const_mul s).add ((hasFDerivAt_const (-(s * ((Real.log (X.detProduct₂ x) : ℝ) : ℂ))) x').sub
    hTd.hasFDerivAt)
  have hψ2 : HasFDerivAt ψ (s • Complex.ofRealCLM.comp ((X.detProduct₂ x')⁻¹ • fderiv ℝ X.detProduct₂ x') + (0 - fderiv ℝ T x')) x' := hψ
  have hexp := (hψ2.cexp).congr_of_eventuallyEq heq
  rw [hexp.fderiv, norm_smul]
  have hk : cexp (ψ x') = ArtinGalois.ConeSegmentHomotopy.kc X s x x' := (heq.eq_of_nhds).symm
  rw [hk]
  have hdd : ‖fderiv ℝ X.detProduct₂ x'‖ ≤ Cd * (1 + ‖x'‖) ^ (∑ _σ : X.Φ, Dd) := by
    have e : fderiv ℝ (fun y => ((X.detProduct₂ y : ℝ) : ℂ)) x' = Complex.ofRealCLM.comp (fderiv ℝ X.detProduct₂ x') :=
      (Complex.ofRealCLM.hasFDerivAt.comp x' hd).fderiv
    have := (bd x hx x').2
    rw [e, norm_ofReal_comp] at this
    exact this
  have hinv : (X.detProduct₂ x')⁻¹ ≤ F * X.sz x' ^ (N * Fintype.card X.Φ) := by
    rw [← norm_inv_prod_det_eq_inv_dete X hx']; exact inv_det_bd X x'
  set W : ℝ := 1 + ‖x'‖
  set Z : ℝ := X.sz x' ^ (N * Fintype.card X.Φ)
  have hW : 1 ≤ W := wt_one X x'
  have hZ : 1 ≤ Z := one_le_pow₀ (one_le_sz X x')
  set D : ℕ := ∑ _σ : X.Φ, Dd
  have hWD : W ^ D ≤ W ^ (D + 1) := pow_le_pow_right₀ hW (Nat.le_succ D)
  have hW1 : W ≤ W ^ (D + 1) := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ (D + 1) := pow_le_pow_right₀ hW (by omega)
  have hψ' : ‖s • Complex.ofRealCLM.comp ((X.detProduct₂ x')⁻¹ • fderiv ℝ X.detProduct₂ x') + (0 - fderiv ℝ T x')‖ ≤
      (‖s‖ * F * Cd + CT) * Z * W ^ (D + 1) := by
    calc _ ≤ ‖s • Complex.ofRealCLM.comp ((X.detProduct₂ x')⁻¹ • fderiv ℝ X.detProduct₂ x')‖ + ‖0 - fderiv ℝ T x'‖ :=
          norm_add_le _ _
      _ = ‖s‖ * ((X.detProduct₂ x')⁻¹ * ‖fderiv ℝ X.detProduct₂ x'‖) + ‖fderiv ℝ T x'‖ := by
          rw [norm_smul, norm_ofReal_comp, norm_smul, zero_sub, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hdp.le)]
      _ ≤ ‖s‖ * ((F * Z) * (Cd * W ^ D)) + CT * W := by
          have hbT := bT x hx x'
          gcongr
      _ ≤ ‖s‖ * ((F * Z) * (Cd * W ^ (D + 1))) + CT * (Z * W ^ (D + 1)) := by
          gcongr
          calc W = 1 * W := (one_mul W).symm
            _ ≤ Z * W ^ (D + 1) := mul_le_mul hZ hW1 (by linarith) (by linarith)
      _ = (‖s‖ * F * Cd + CT) * Z * W ^ (D + 1) := by ring
  have hkc := h0 x hx x' hx'
  calc ‖ArtinGalois.ConeSegmentHomotopy.kc X s x x'‖ * ‖s • Complex.ofRealCLM.comp ((X.detProduct₂ x')⁻¹ • fderiv ℝ X.detProduct₂ x') + (0 - fderiv ℝ T x')‖
      ≤ (C0 * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * ((‖s‖ * F * Cd + CT) * Z * W ^ (D + 1)) :=
        mul_le_mul hkc hψ' (norm_nonneg _) (by positivity)
    _ = _ := by ring

end ArtinGaloisProofs.z6ker
