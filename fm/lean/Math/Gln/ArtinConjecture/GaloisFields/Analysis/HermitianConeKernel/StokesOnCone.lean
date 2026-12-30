import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.LineIntegral
set_option autoImplicit false
open Set Filter Topology Complex Matrix MeasureTheory
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

theorem stokesCP : ArtinGalois.ConeSegmentHomotopy.StokesCP := by
  unfold ArtinGalois.ConeSegmentHomotopy.StokesCP ForallSetups
  intro hGam K _ _ N X P
  obtain ⟨r0, hr0⟩ := hGam K N X P
  refine ⟨max r0 P, fun t c ht hc G hG hbd w => ?_⟩
  obtain ⟨C, hC⟩ := hbd
  have ht0 : r0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htP : (P : ℝ) < t := lt_of_le_of_lt (le_max_right _ _) ht
  have hmeas := ArtinGaloisProofs.z6quo.cone_meas X
  have hint0 := hr0 t c ht0 hc
  have hexp : ∀ x' ∈ X.cone, Real.exp (-c * ∑ σ, ∑ i, x' σ i i) ≤ 1 := fun x' hx' => by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ∑ σ, ∑ i, x' σ i i :=
      Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ => ArtinGaloisProofs.GindikinIntegralSplit.diag_nn (x' σ) (hx' σ) i
    nlinarith
  have hA : ∀ x' ∈ X.cone, 0 ≤ X.sz x' ^ P * X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) := fun x' hx' =>
    mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_sz X x')) P)
      (Real.rpow_nonneg (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx').le _)) (Real.exp_pos _).le
  have hCb : ∀ x' ∈ X.cone, C * X.sz x' ^ P * X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) ≤
      max C 0 * (X.sz x' ^ P * X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) := fun x' hx' => by
    rw [mul_assoc, mul_assoc, ← mul_assoc (X.sz x' ^ P)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hA x' hx')
  have hFm : Measurable (fun x' => fderiv ℝ G x' w) := measurable_fderiv_apply_const ℝ G w
  have hFi : IntegrableOn (fun x' => fderiv ℝ G x' w) X.cone := by
    refine Integrable.mono' (hint0.const_mul (max C 0 * ‖w‖)) hFm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun x' hx' => ?_)
    calc ‖fderiv ℝ G x' w‖ ≤ ‖fderiv ℝ G x'‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (max C 0 * (X.sz x' ^ P * X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i))) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (((hC x' hx').2).trans (hCb x' hx')) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨hFi, ?_⟩
  have hGi : IntegrableOn G X.cone := by
    refine Integrable.mono' (hint0.const_mul (max C 0)) ((hG.continuousOn).aestronglyMeasurable hmeas) ?_
    refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun x' hx' => ?_)
    exact ((hC x' hx').1).trans (hCb x' hx')
  have hGc : Continuous (X.cone.indicator G) := by
    refine ext_cont X hG.continuousOn htP (C := max C 0) fun x' hx' => ?_
    calc ‖G x'‖ ≤ max C 0 * (X.sz x' ^ P * X.detProduct₂ x' ^ t * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) :=
          ((hC x' hx').1).trans (hCb x' hx')
      _ ≤ max C 0 * (X.sz x' ^ P * X.detProduct₂ x' ^ t * 1) := by
          have h1 := mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_sz X x')) P)
            (Real.rpow_nonneg (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx').le t)
          have h2 := hexp x' hx'
          have h3 := le_max_right C 0
          gcongr
      _ = _ := by ring
  set Ft : X.H → X.δ → ℂ := X.cone.indicator (fun x' => fderiv ℝ G x' w) with hFt
  set Gt : X.H → X.δ → ℂ := X.cone.indicator G with hGt
  have hFti : Integrable Ft := by rw [hFt]; exact IntegrableOn.integrable_indicator (f := fun x' => fderiv ℝ G x' w) (μ := volume) hFi hmeas
  have hGti : Integrable Gt := by rw [hGt]; exact IntegrableOn.integrable_indicator (f := G) (μ := volume) hGi hmeas
  set Φ : X.H × ℝ → X.δ → ℂ := fun p => Ft (p.1 + p.2 • w) with hΦ
  have hΦm : Measurable Φ :=
    (hFm.indicator hmeas).comp (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hΦi : Integrable Φ ((volume : Measure X.H).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [integrable_prod_iff' hΦm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun σ => hFti.comp_add_right (σ • w), ?_⟩
    have e : (fun σ : ℝ => ∫ x, ‖Φ (x, σ)‖) = fun _ => ∫ x, ‖Ft x‖ := funext fun σ => by
      simp only [hΦ]; exact integral_add_right_eq_self (fun x => ‖Ft x‖) (σ • w)
    rw [e]
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hae := ((integrable_prod_iff hΦm.aestronglyMeasurable).1 hΦi).1
  have hswap := integral_integral_swap (f := fun x σ => Φ (x, σ)) hΦi
  have hL : ∫ x, ∫ σ in Ioc (0 : ℝ) 1, Φ (x, σ) = ∫ x, (Gt (x + w) - Gt x) := by
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    show ∫ σ in Ioc (0 : ℝ) 1, Φ (x, σ) = Gt (x + w) - Gt x
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact integral_indicator_fderiv_line_eq_sub X hG hGc x w ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hx)
  have hL0 : ∫ x, (Gt (x + w) - Gt x) = 0 := by
    rw [integral_sub (hGti.comp_add_right w) hGti, integral_add_right_eq_self, sub_self]
  have hR : ∫ σ in Ioc (0 : ℝ) 1, ∫ x, Φ (x, σ) = ∫ x, Ft x := by
    have e : ∀ σ : ℝ, ∫ x, Φ (x, σ) = ∫ x, Ft x := fun σ => integral_add_right_eq_self Ft (σ • w)
    simp only [e]
    rw [setIntegral_const]
    simp [Real.volume_Ioc]
  rw [← integral_indicator hmeas]
  calc ∫ x, Ft x = ∫ σ in Ioc (0 : ℝ) 1, ∫ x, Φ (x, σ) := hR.symm
    _ = ∫ x, ∫ σ in Ioc (0 : ℝ) 1, Φ (x, σ) := hswap.symm
    _ = 0 := hL.trans hL0

end ArtinGaloisProofs.z6ker
