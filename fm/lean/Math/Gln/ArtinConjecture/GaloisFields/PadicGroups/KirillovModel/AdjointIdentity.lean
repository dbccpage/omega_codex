import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.MirabolicSubgroup
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.LocalAdjointness
set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem integrable_dom (P0 : Set G) (hP0 : IsCompact P0) (μ0 : Measure G) [IsFiniteMeasure μ0] (hμ0 : μ0 P0ᶜ = 0)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SFinite μ] (C : Set G) (hC : IsCompact C) (M : ℝ)
    (f : G × G → ℂ) (hf : AEStronglyMeasurable f (μ.prod μ0))
    (hb : ∀ g p, p ∈ P0 → f (g, p) ≠ 0 → g ∈ C ∧ ‖f (g, p)‖ ≤ M) : Integrable f (μ.prod μ0) := by
  have hs : MeasurableSet (C ×ˢ P0) := hC.isClosed.measurableSet.prod hP0.isClosed.measurableSet
  have hfin : (μ.prod μ0) (C ×ˢ P0) ≠ ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hC.measure_lt_top.ne (measure_ne_top _ _)
  have hprod : ∀ᵐ q ∂(μ.prod μ0), q.2 ∈ P0 := by
    rw [ae_iff]
    have : {q : G × G | ¬ q.2 ∈ P0} = Set.univ ×ˢ P0ᶜ := by ext q; simp
    rw [this, Measure.prod_prod, hμ0, mul_zero]
  refine Integrable.mono' ((integrableOn_const (C := max M 0) hfin).integrable_indicator hs) hf ?_
  filter_upwards [hprod] with q hq
  by_cases h0 : f q = 0
  · rw [h0, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  · obtain ⟨hg, hle⟩ := hb q.1 q.2 hq h0
    rw [Set.indicator_of_mem (show q ∈ C ×ˢ P0 from ⟨hg, hq⟩)]
    exact hle.trans (le_max_left _ _)

theorem adj_core (P0 : Set G) (hP0 : IsCompact P0) (ψ0 : G → ℂ) (hψc : Continuous ψ0)
    (hψi : ∀ p ∈ P0, (ψ0 p⁻¹)⁻¹ = ψ0 p) (hψn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
    (μ0 : Measure G) [IsFiniteMeasure μ0] (hμ0 : μ0 P0ᶜ = 0) (hinv : μ0.map (fun g => g⁻¹) = μ0)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (h W : G → ℂ) (hh : Continuous h)
    (hhc : HasCompactSupport h) (hW : Continuous W) :
    ∫ g, (∫ p, (ψ0 p)⁻¹ * h (g * p) ∂μ0) * W g ∂μ = ∫ g, h g * (∫ p, ψ0 p * W (g * p) ∂μ0) ∂μ := by
  have hae : ∀ᵐ p ∂μ0, p ∈ P0 := ae_iff.2 hμ0
  obtain ⟨Mh, hMh⟩ := hh.bounded_above_of_compact_support hhc
  have hK : IsCompact (tsupport h) := hhc
  have hC1 : IsCompact ((fun q : G × G => q.1 * q.2⁻¹) '' (tsupport h ×ˢ P0)) :=
    (hK.prod hP0).image (by fun_prop)
  have hC2 : IsCompact ((fun q : G × G => q.1 * q.2) '' (tsupport h ×ˢ P0)) :=
    (hK.prod hP0).image (by fun_prop)
  obtain ⟨M1, hM1⟩ := hC1.exists_bound_of_continuousOn hW.continuousOn
  obtain ⟨M2, hM2⟩ := hC2.exists_bound_of_continuousOn hW.continuousOn
  have hI1 : Integrable (Function.uncurry fun g p => (ψ0 p)⁻¹ * h (g * p) * W g) (μ.prod μ0) := by
    refine integrable_dom P0 hP0 μ0 hμ0 μ _ hC1 (Mh * M1) _ ?_ ?_
    · exact (((hψc.measurable.comp measurable_snd).inv.mul
        (hh.measurable.comp (measurable_fst.mul measurable_snd))).mul
        (hW.measurable.comp measurable_fst)).aestronglyMeasurable
    · intro g p hp hne
      simp only [Function.uncurry_apply_pair] at hne ⊢
      have hgp : g * p ∈ tsupport h := subset_tsupport _ (fun h0 => hne (by rw [h0]; simp))
      have hg : g ∈ (fun q : G × G => q.1 * q.2⁻¹) '' (tsupport h ×ˢ P0) :=
        ⟨(g * p, p), ⟨hgp, hp⟩, by simp⟩
      refine ⟨hg, ?_⟩
      rw [norm_mul, norm_mul, norm_inv, hψn p hp, inv_one, one_mul]
      exact mul_le_mul (hMh _) (hM1 g hg) (norm_nonneg _) ((norm_nonneg (h (g * p))).trans (hMh _))
  have hI2 : Integrable (Function.uncurry fun g p => ψ0 p * h g * W (g * p)) (μ.prod μ0) := by
    refine integrable_dom P0 hP0 μ0 hμ0 μ _ hK (Mh * M2) _ ?_ ?_
    · exact (((hψc.measurable.comp measurable_snd).mul (hh.measurable.comp measurable_fst)).mul
        (hW.measurable.comp (measurable_fst.mul measurable_snd))).aestronglyMeasurable
    · intro g p hp hne
      simp only [Function.uncurry_apply_pair] at hne ⊢
      have hg : g ∈ tsupport h := subset_tsupport _ (fun h0 => hne (by rw [h0]; simp))
      have hgp : g * p ∈ (fun q : G × G => q.1 * q.2) '' (tsupport h ×ˢ P0) := ⟨(g, p), ⟨hg, hp⟩, rfl⟩
      refine ⟨hg, ?_⟩
      rw [norm_mul, norm_mul, hψn p hp, one_mul]
      exact mul_le_mul (hMh _) (hM2 _ hgp) (norm_nonneg _) ((norm_nonneg (h g)).trans (hMh _))
  calc ∫ g, (∫ p, (ψ0 p)⁻¹ * h (g * p) ∂μ0) * W g ∂μ
      = ∫ g, ∫ p, (ψ0 p)⁻¹ * h (g * p) * W g ∂μ0 ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ p, ∫ g, (ψ0 p)⁻¹ * h (g * p) * W g ∂μ ∂μ0 := integral_integral_swap hI1
    _ = ∫ p, ∫ g, (ψ0 p)⁻¹ * h g * W (g * p⁻¹) ∂μ ∂μ0 := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [← integral_mul_right_eq_self (fun g => (ψ0 p)⁻¹ * h g * W (g * p⁻¹)) p]
        simp only [mul_inv_cancel_right]
    _ = ∫ p, ∫ g, (ψ0 p⁻¹)⁻¹ * h g * W (g * p) ∂μ ∂μ0 := by
        conv_lhs => rw [← hinv]
        rw [show (fun g : G => g⁻¹) = ⇑(MeasurableEquiv.inv G) from rfl, integral_map_equiv]
        simp only [MeasurableEquiv.inv_apply, inv_inv]
    _ = ∫ p, ∫ g, ψ0 p * h g * W (g * p) ∂μ ∂μ0 := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with p hp
        simp only [hψi p hp]
    _ = ∫ g, ∫ p, ψ0 p * h g * W (g * p) ∂μ0 ∂μ := (integral_integral_swap hI2).symm
    _ = ∫ g, h g * (∫ p, ψ0 p * W (g * p) ∂μ0) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp only
        ring

end ArtinGaloisProofs.LocalAdjointness
