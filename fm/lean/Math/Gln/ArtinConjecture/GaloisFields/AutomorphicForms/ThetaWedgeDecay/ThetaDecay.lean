import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaWedgeDecay.ChainRule
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizDecay
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy ArtinGaloisProofs.OmegaIntegrability ArtinGalois.ThetaKernelLeibniz
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem thDec (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) {α : Frac X.ι} (hα : Good α) {x : X.H}
    (hDom : ∀ y ∈ X.cone, (fun i j => X.form x y i j) ∈ Dom X.ι)
    {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (M : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ C, ∀ r : ℝ, 0 < r → ∀ w : X.ι → X.H × X.H,
      ‖Θf X α w (r • y) x‖ ≤
        c * ((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) * (min r r⁻¹) ^ M * ∏ i, ‖w i‖ ∧
      DifferentiableAt ℝ (fun y' => Θf X α w y' x) (r • y) ∧
      ‖fderiv ℝ (fun y' => Θf X α w y' x) (r • y)‖ ≤
        c * ((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) * (min r r⁻¹) ^ M * ∏ i, ‖w i‖ := by
  obtain ⟨B, hB0, hB⟩ := Ψj_bd X x hC
  set CH : Set (X.ι → X.ι → ℂ) := (fun y : X.H => (Ψj X x (y, 0)).1) '' C with hCH
  have hCHc : IsCompact CH :=
    hC.image ((contDiff_psi_j X x).continuous.fst.comp (continuous_id.prodMk continuous_const))
  have hCHD : CH ⊆ Dom X.ι := by
    rintro _ ⟨y, hy, rfl⟩
    exact hDom y (hCc hy)
  obtain ⟨c0, hc0⟩ := (hD X.ι α hα).2 CH hCHD hCHc 0 M (2 * B)
  obtain ⟨c1, hc1⟩ := (hD X.ι α hα).2 CH hCHD hCHc 1 M (2 * B)
  have hT : ContDiffOn ℝ ∞ (T X α) (Dom X.ι ×ˢ Set.univ) := (hD X.ι α hα).1
  have hDO : IsOpen (Dom X.ι ×ˢ (Set.univ : Set (X.ι → X.ι → X.ι → ℂ))) :=
    ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ
  refine ⟨|c0| + 2 * |c1| * B, by positivity, fun y hy r hr w => ?_⟩
  have hs1 : 1 ≤ max 1 r := le_max_left _ _
  have ht1 : 1 ≤ max 1 r⁻¹ := le_max_left _ _
  have hrt : r⁻¹ ≤ max 1 r⁻¹ := le_max_right _ _
  have hm0 : 0 ≤ min r r⁻¹ := le_min hr.le (inv_nonneg.2 hr.le)
  obtain ⟨hΨ, hdΨ⟩ := hB y hy (nw X w) (norm_nw_le_one X w)
  have hH : (Ψj X x (y, nw X w)).1 ∈ CH := ⟨y, hy, rfl⟩
  have hA : ‖(ThetaPieceScaling X r (Ψj X x (y, nw X w))).2‖ ≤ 2 * B := by
    have h2 : ‖(Ψj X x (y, nw X w)).2.1‖ ≤ B := ((norm_fst_le _).trans (norm_snd_le _)).trans hΨ
    have h3 : ‖(Ψj X x (y, nw X w)).2.2‖ ≤ B := ((norm_snd_le _).trans (norm_snd_le _)).trans hΨ
    rw [Lr_apply, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    have ha : ‖r • (Ψj X x (y, nw X w)).2.1 + (Ψj X x (y, nw X w)).2.2‖ ≤ max 1 r * B + B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      gcongr
      exact le_max_right _ _
    calc (max 1 r)⁻¹ * ‖r • (Ψj X x (y, nw X w)).2.1 + (Ψj X x (y, nw X w)).2.2‖
        ≤ (max 1 r)⁻¹ * (max 1 r * B + B) := by gcongr
      _ = B + (max 1 r)⁻¹ * B := by field_simp
      _ ≤ B + 1 * B := by gcongr; exact inv_le_one_of_one_le₀ hs1
      _ = 2 * B := by ring
  have e : ThetaPieceScaling X r (Ψj X x (y, nw X w)) = (r • (Ψj X x (y, nw X w)).1, (ThetaPieceScaling X r (Ψj X x (y, nw X w))).2) := rfl
  have hptD : ThetaPieceScaling X r (Ψj X x (y, nw X w)) ∈ Dom X.ι ×ˢ Set.univ :=
    ⟨ArtinGaloisProofs.ThetaSmoothness.dom_smul (hCHD hH) hr, Set.mem_univ _⟩
  have hT0 : ‖T X α (ThetaPieceScaling X r (Ψj X x (y, nw X w)))‖ ≤ c0 * (min r r⁻¹) ^ M := by
    have h := hc0 _ hH _ hA r hr
    rw [← e, norm_iteratedFDeriv_zero] at h
    exact h
  have hT1 : ‖fderiv ℝ (T X α) (ThetaPieceScaling X r (Ψj X x (y, nw X w)))‖ ≤ c1 * (min r r⁻¹) ^ M := by
    have h := hc1 _ hH _ hA r hr
    rw [← e, norm_iteratedFDeriv_one] at h
    exact h
  have hTd : DifferentiableAt ℝ (T X α) (ThetaPieceScaling X r (Ψj X x (y, nw X w))) :=
    (hT.contDiffAt (hDO.mem_nhds hptD)).differentiableAt (by simp)
  have hD' := hasD X hr (nw X w) hTd
  have hDy : ‖(fderiv ℝ (Ψj X x) (y, nw X w)).comp (ContinuousLinearMap.inl ℝ X.H (X.ι → X.H × X.H))‖ ≤ B :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      calc _ ≤ B * 1 := mul_le_mul hdΨ (ContinuousLinearMap.norm_inl_le_one ℝ _ _) (norm_nonneg _) hB0
        _ = B := mul_one _)
  have hsc : ‖r⁻¹ • ContinuousLinearMap.id ℝ X.H‖ ≤ r⁻¹ := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    calc r⁻¹ * ‖ContinuousLinearMap.id ℝ X.H‖ ≤ r⁻¹ * 1 := by
          gcongr; exact ContinuousLinearMap.norm_id_le
      _ = r⁻¹ := mul_one _
  have hL := Lr_norm X hr.le
  have hc1m : 0 ≤ c1 * (min r r⁻¹) ^ M := (norm_nonneg _).trans hT1
  have hcomp : ‖(fderiv ℝ (T X α) (ThetaPieceScaling X r (Ψj X x (y, nw X w)))).comp ((ThetaPieceScaling X r).comp
      (((fderiv ℝ (Ψj X x) (y, nw X w)).comp (ContinuousLinearMap.inl ℝ X.H (X.ι → X.H × X.H))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ X.H)))‖ ≤ (c1 * (min r r⁻¹) ^ M) * (2 * max 1 r * (B * r⁻¹)) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hT1
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hL
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hDy hsc (norm_nonneg _) hB0))
        (norm_nonneg _) (by positivity))) (norm_nonneg _) hc1m)
  have hdn : ‖fderiv ℝ (fun y' => Θf X α (nw X w) y' x) (r • y)‖ ≤
      (max 1 r) ^ Fintype.card X.ι * ((c1 * (min r r⁻¹) ^ M) * (2 * max 1 r * (B * r⁻¹))) := by
    rw [hD'.fderiv]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
  have hvn : ‖Θf X α (nw X w) (r • y) x‖ ≤ (max 1 r) ^ Fintype.card X.ι * (c0 * (min r r⁻¹) ^ M) := by
    rw [Θf_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hT0
  have hfun : (fun y' => Θf X α w y' x) = fun y' => (∏ i, ((‖w i‖ : ℝ) : ℂ)) * Θf X α (nw X w) y' x := by
    funext y'; exact thetaf_eq_prod_norm_mul_nw X α w y' x
  have hPn : ‖(∏ i, ((‖w i‖ : ℝ) : ℂ))‖ = ∏ i, ‖w i‖ := by
    rw [norm_prod]; simp
  have hW0 : 0 ≤ ∏ i, ‖w i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hE : (max 1 r) ^ Fintype.card X.ι ≤ (max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹ := by
    rw [pow_succ, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hs1 ht1)
  have hcc : |c0| ≤ |c0| + 2 * |c1| * B := by nlinarith [abs_nonneg c1]
  have hcc' : 2 * |c1| * B ≤ |c0| + 2 * |c1| * B := by nlinarith [abs_nonneg c0]
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaf_eq_prod_norm_mul_nw, norm_mul, hPn]
    have hc0' : c0 * (min r r⁻¹) ^ M ≤ |c0| * (min r r⁻¹) ^ M := by gcongr; exact le_abs_self _
    calc (∏ i, ‖w i‖) * ‖Θf X α (nw X w) (r • y) x‖
        ≤ (∏ i, ‖w i‖) * ((max 1 r) ^ Fintype.card X.ι * (|c0| * (min r r⁻¹) ^ M)) := by
          gcongr; exact hvn.trans (by gcongr)
      _ ≤ (∏ i, ‖w i‖) * (((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) *
          ((|c0| + 2 * |c1| * B) * (min r r⁻¹) ^ M)) := by gcongr
      _ = _ := by ring
  · rw [hfun]
    exact (hD'.differentiableAt).const_mul _
  · rw [hfun, ((hD'.differentiableAt).hasFDerivAt.const_mul _).fderiv, norm_smul, hPn]
    have hc1' : c1 * (min r r⁻¹) ^ M ≤ |c1| * (min r r⁻¹) ^ M := by gcongr; exact le_abs_self _
    calc (∏ i, ‖w i‖) * ‖fderiv ℝ (fun y' => Θf X α (nw X w) y' x) (r • y)‖
        ≤ (∏ i, ‖w i‖) * ((max 1 r) ^ Fintype.card X.ι *
            ((|c1| * (min r r⁻¹) ^ M) * (2 * max 1 r * (B * max 1 r⁻¹)))) := by
          gcongr; exact hdn.trans (by gcongr)
      _ = (∏ i, ‖w i‖) * (((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) *
            ((2 * |c1| * B) * (min r r⁻¹) ^ M)) := by ring
      _ ≤ (∏ i, ‖w i‖) * (((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) *
            ((|c0| + 2 * |c1| * B) * (min r r⁻¹) ^ M)) := by gcongr
      _ = _ := by ring

end ArtinGaloisProofs.OmegaLeibnizDecay
