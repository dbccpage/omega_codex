import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BandIntegrals.SelfAdjointConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionSelfAdjointBand
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem bandConvolutionSelfAdjoint_of_bandVolumeFinite : ConverseTheoremPreliminaries.St_base → St_ht → St_ht2 → BandVolumeFinite → BandConvolutionSelfAdjoint := by
  intro hb hht _ hband k _ _ _ m r M α z w c c' F H hm hK hw hz hF hqF hHc hqH hRD hcc hdz
  have hom := (hb.om k m).lnd
  set S : Set (G k m) := {g | lnd g ∈ Set.Ico 0 w} with hSdef
  have hS : MeasurableSet S := hom.1.measurable measurableSet_Ico
  have hfin : IsFiniteMeasure (mb k m w) := ⟨by
    simp only [mb, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono fun g (hg : lnd g ∈ Set.Ico 0 w) =>
        ((Set.Ico_subset_Icc_self : Set.Ico (0:ℝ) w ⊆ Set.Icc 0 w) hg : lnd g ∈ Set.Icc 0 w))
      ((hband k m hm).1 0 w)⟩
  have hμS : ∀ᵐ g ∂mb k m w, g ∈ S := by
    simp only [mb]
    exact ae_restrict_mem hS
  have : (Measure.haar : Measure (G k m)).IsMulRightInvariant := (hb.unimodular₂ k m).1
  have : (Measure.haar : Measure (G k m)).IsInvInvariant := GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint.inv_of_right _
  have hαi : Integrable (fun y => (α y : ℂ)) (Measure.haar : Measure (G k m)) :=
    (continuous_ofReal.comp hK.cont).integrable_of_hasCompactSupport (hK.cpt.comp_left Complex.ofReal_zero)
  have hαr : Integrable α (Measure.haar : Measure (G k m)) :=
    hK.cont.integrable_of_hasCompactSupport hK.cpt
  have hKc : IsCompact (tsupport α) := hK.cpt
  have hα0 : ∀ y, y ∉ tsupport α → α y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  obtain ⟨C1, hC1⟩ := moderate_mul_rapidDecay_bounded_on_band hht hF hqF hRD hKc 0 w
  have h1 : Integrable (Function.uncurry fun g y => (α y : ℂ) * F (g * y) * H g)
      ((mb k m w).prod (Measure.haar : Measure (G k m))) := by
    refine int_prod hS hμS α hαr _ ?_ C1 fun g hg y => ?_
    · exact ((continuous_ofReal.comp (hK.cont.comp continuous_snd)).mul
        (hF.1.comp (continuous_fst.mul continuous_snd))).mul (hHc.comp continuous_fst)
    show ‖(α y : ℂ) * F (g * y) * H g‖ ≤ C1 * ‖α y‖
    by_cases hy : y ∈ tsupport α
    · rw [norm_mul, norm_mul, Complex.norm_real, mul_assoc, mul_comm C1]
      exact mul_le_mul_of_nonneg_left (hC1 g (Set.Ico_subset_Icc_self hg) y hy) (norm_nonneg _)
    · simp [hα0 y hy]
  obtain ⟨L, hL⟩ := hKc.inv.exists_bound_of_continuousOn hom.1.continuousOn
  obtain ⟨C2, hC2⟩ := moderate_mul_rapidDecay_bounded_on_band hht hF hqF hRD hKc (-L) (w + L)
  have h2 : Integrable (Function.uncurry fun g y => F g * ((α y : ℂ) * H (g * y⁻¹)))
      ((mb k m w).prod (Measure.haar : Measure (G k m))) := by
    refine int_prod hS hμS α hαr _ ?_ C2 fun g hg y => ?_
    · exact (hF.1.comp continuous_fst).mul ((continuous_ofReal.comp (hK.cont.comp continuous_snd)).mul
        (hHc.comp (continuous_fst.mul continuous_snd.inv)))
    show ‖F g * ((α y : ℂ) * H (g * y⁻¹))‖ ≤ C2 * ‖α y‖
    by_cases hy : y ∈ tsupport α
    · have hl := hL y⁻¹ (Set.inv_mem_inv.2 hy)
      rw [Real.norm_eq_abs, abs_le] at hl
      have hlg : lnd (g * y⁻¹) ∈ Set.Icc (-L) (w + L) := by
        rw [hom.2.1]
        exact ⟨by linarith [hg.1], by linarith [hg.2]⟩
      have e := hC2 (g * y⁻¹) hlg y hy
      rw [inv_mul_cancel_right] at e
      rw [norm_mul, norm_mul, Complex.norm_real]
      calc ‖F g‖ * (‖α y‖ * ‖H (g * y⁻¹)‖) = ‖F g‖ * ‖H (g * y⁻¹)‖ * ‖α y‖ := by ring
        _ ≤ C2 * ‖α y‖ := mul_le_mul_of_nonneg_right e (norm_nonneg _)
    · simp [hα0 y hy]
  have hstep : ∀ y, ∫ g, (α y : ℂ) * F (g * y) * H g ∂mb k m w =
      ∫ g, F g * ((α y : ℂ) * H (g * y⁻¹)) ∂mb k m w := by
    intro y
    have hmeas : Measurable fun g => F g * ((α y : ℂ) * H (g * y⁻¹)) :=
      (hF.1.mul (continuous_const.mul (hHc.comp (continuous_id.mul continuous_const)))).measurable
    have hq : IsInvariantRationalUnipotentFromRow m fun g => F g * ((α y : ℂ) * H (g * y⁻¹)) := fun γ g hγ => by
      show F (rat γ * g) * ((α y : ℂ) * H (rat γ * g * y⁻¹)) = F g * ((α y : ℂ) * H (g * y⁻¹))
      rw [hqF γ g hγ, show rat γ * g * y⁻¹ = rat γ * (g * y⁻¹) from mul_assoc _ _ _, hqH γ _ hγ]
    have hd : ∀ g, (fun g => F g * ((α y : ℂ) * H (g * y⁻¹))) (blockScalarDiagonal m z * g) =
        (fun g => F g * ((α y : ℂ) * H (g * y⁻¹))) g := fun g => by
      show F (blockScalarDiagonal m z * g) * ((α y : ℂ) * H (blockScalarDiagonal m z * g * y⁻¹)) = F g * ((α y : ℂ) * H (g * y⁻¹))
      rw [(hdz g).1, mul_assoc (blockScalarDiagonal m z : G k m), (hdz _).2]
      linear_combination (F g * ((α y : ℂ) * H (g * y⁻¹))) * hcc
    have e := ((hband k m hm).2 z w _ hw hz hmeas hq hd).1 y
    rw [← e]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [mul_inv_cancel_right]
    ring
  have hinv : ∀ g, ∫ y, F g * ((α y : ℂ) * H (g * y⁻¹)) ∂Measure.haar = F g * cv α H g := by
    intro g
    rw [integral_const_mul]
    congr 1
    have e := integral_inv_eq_self (fun y => (α y⁻¹ : ℂ) * H (g * y)) (Measure.haar : Measure (G k m))
    simp only [inv_inv, hK.inv] at e
    exact e
  calc ∫ g, cv α F g * H g ∂mb k m w
      = ∫ g, ∫ y, (α y : ℂ) * F (g * y) * H g ∂Measure.haar ∂mb k m w :=
        integral_congr_ae (Eventually.of_forall fun g => (integral_mul_const (H g) _).symm)
    _ = ∫ y, ∫ g, (α y : ℂ) * F (g * y) * H g ∂mb k m w ∂Measure.haar := integral_integral_swap h1
    _ = ∫ y, ∫ g, F g * ((α y : ℂ) * H (g * y⁻¹)) ∂mb k m w ∂Measure.haar :=
        integral_congr_ae (Eventually.of_forall hstep)
    _ = ∫ g, ∫ y, F g * ((α y : ℂ) * H (g * y⁻¹)) ∂Measure.haar ∂mb k m w := (integral_integral_swap h2).symm
    _ = ∫ g, F g * cv α H g ∂mb k m w := integral_congr_ae (Eventually.of_forall hinv)

end GeneralLinearForms.GodementJacquet.ConvolutionSelfAdjointBand
