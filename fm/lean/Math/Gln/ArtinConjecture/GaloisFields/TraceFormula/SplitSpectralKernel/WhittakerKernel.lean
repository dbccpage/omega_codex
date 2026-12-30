import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.KernelInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGaloisProofs.SplitMirabolicAverage

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r' : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (hes : Continuous e.symm)

include he hes in
theorem core (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {ι : Type} (hF : ι → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ)
    (hFlc : ∀ i, IsLocallyConstant (hF i) ∧ HasCompactSupport (hF i))
    (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K)) (P0 : Subgroup ((g.Qs v h).x.G (r' + 1)))
    (ψ0 : (g.Qs v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qs v h).x.G (r' + 1)))
    (hP1 : IsCompactMirabolicDatum (g.Qs v h).D.ψ V₀ P0 ψ0) (hP2 : IsCompactMirabolicDatum (g.Qs v h).D.ψ⁻¹ V₀ P0 (fun g => (ψ0 g)⁻¹))
    (hH : IsHaarProbabilityOnSubgroup P0 μ0) (K' : (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ)
    (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (r' + 1)) (hg1 : σ₁.Generic) (hg2 : σ₂.Generic)
    (hL : MirabolicKernelSpecialSplit) (hE : ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic.SpecialVectorExistsMirabolic) (hSA : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.InvariantSumOfCosetIndicators)
    (hloc1 : ∀ U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)), IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) →
      IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) → ∀ c₂,
      (fun c₁ => K' (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (splitPlacePoint g v h e c₁ c₂))) ∈ σ₁.Wh (g.Qs v h).D.ψ⁻¹)
    (hloc2 : ∀ U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)), IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) →
      IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) → ∀ c₁,
      (fun c₂ => K' (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (splitPlacePoint g v h e c₁ c₂))) ∈ σ₂.Wh (g.Qs v h).D.ψ)
    (hav : ∀ i, K' (hF i) = K' (av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 (hF i)))) :
    ∃ (C : ℂ) (W₁ W₂ : (g.Qs v h).x.G (r' + 1) → ℂ), W₁ ∈ σ₁.Wh (g.Qs v h).D.ψ⁻¹ ∧ W₂ ∈ σ₂.Wh (g.Qs v h).D.ψ ∧
      SpecialD (g.Qs v h).D V₀ W₁ ∧ SpecialD (g.Qs v h).D V₀ W₂ ∧ IsLocallyConstant W₁ ∧ IsLocallyConstant W₂ ∧
      ∀ i, K' (hF i) = C * ∫ y, hF i y * (W₁ (y (i1 g v h)) *
        W₂ (Matrix.GeneralLinearGroup.map e.toRingHom (y (i2 g v h)))) ∂μ := by
  have hc := hP1.1
  have hψc := hP1.2.2.2.2.1
  have hmul := hP1.2.2.2.2.2.1
  have hn := hP1.2.2.2.2.2.2.1
  let ιU := {U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)) //
    IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) ∧ IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)))}
  let K2 : ιU → (g.Qs v h).x.G (r' + 1) → (g.Qs v h).x.G (r' + 1) → ℂ := fun U a b =>
    K' (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U.1 (splitPlacePoint g v h e a b)) / (μ U.1).toReal
  have hK1 : ∀ U c₂, (fun c₁ => K2 U c₁ c₂) ∈ σ₁.Wh (g.Qs v h).D.ψ⁻¹ := fun U c₂ => by
    have := const_mul_mem_whittaker (hloc1 U.1 U.2.1 U.2.2 c₂) (((μ U.1).toReal : ℂ)⁻¹)
    simpa only [K2, div_eq_inv_mul] using this
  have hK2 : ∀ U c₁, (fun c₂ => K2 U c₁ c₂) ∈ σ₂.Wh (g.Qs v h).D.ψ := fun U c₁ => by
    have := const_mul_mem_whittaker (hloc2 U.1 U.2.1 U.2.2 c₁) (((μ U.1).toReal : ℂ)⁻¹)
    simpa only [K2, div_eq_inv_mul] using this
  have hKi : ∀ U, ∃ U₁ U₂ : Subgroup ((g.Qs v h).x.G (r' + 1)), IsOpen (U₁ : Set ((g.Qs v h).x.G (r' + 1))) ∧
      IsOpen (U₂ : Set ((g.Qs v h).x.G (r' + 1))) ∧
      ∀ c₁ c₂, ∀ p₁ ∈ U₁, ∀ p₂ ∈ U₂, K2 U (c₁ * p₁) (c₂ * p₂) = K2 U c₁ c₂ := fun U =>
    ⟨sub1 g v h e U.1, sub2 g v h e U.1, sub1_open g v h e he hes U.1 U.2.1, sub2_open g v h e he hes U.1 U.2.1,
      fun c₁ c₂ p₁ h₁ p₂ h₂ => by simp only [K2]; rw [ker_inv g v h e U.1 K' c₁ c₂ p₁ p₂ h₁ h₂]⟩
  obtain ⟨W₁, W₂, hW₁, hW₂, hS₁, hS₂, hl₁, hl₂, hcU⟩ :=
    tensor (g.Qs v h).D V₀ P0 ψ0 μ0 hP1 hP2 hH σ₁ σ₂ hg1 hg2 hL hE K2 hK1 hK2 hKi
  choose cU hcU using hcU
  set I : ι → ℂ := fun i => ∫ y, hF i y * (W₁ (y (i1 g v h)) *
    W₂ (Matrix.GeneralLinearGroup.map e.toRingHom (y (i2 g v h)))) ∂μ with hI
  have key : ∀ i (U : ιU), (∀ y, ∀ u ∈ U.1, av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 (hF i)) (y * u) =
      av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 (hF i)) y) → K' (hF i) = cU U * I i := by
    intro i U hU
    rw [hav i, level_id g v h e he hes P0 ψ0 μ0 hc hψc hmul hn hH μ U.1 U.2.1 U.2.2 K' hSA (hF i) (hFlc i).1
      (hFlc i).2 hU]
    have e2 : ∀ y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1), characterAverageTwoVariables μ0 ψ0 (fun g => (ψ0 g)⁻¹)
        (fun a b => K' (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U.1 (splitPlacePoint g v h e a b)) / (μ U.1).toReal) (y (i1 g v h))
        (Matrix.GeneralLinearGroup.map e.toRingHom (y (i2 g v h))) =
        cU U * W₁ (y (i1 g v h)) * W₂ (Matrix.GeneralLinearGroup.map e.toRingHom (y (i2 g v h))) :=
      fun y => hcU U _ _
    simp only [e2, hI]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show _ = _; ring
  have hlev : ∀ i, ∃ U : ιU, ∀ y, ∀ u ∈ U.1, av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 (hF i)) (y * u) =
      av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 (hF i)) y := fun i => by
    obtain ⟨hF1l, hF1s⟩ := fstAverage_locallyConstant_compactSupport g v h e he hes μ0 ψ0 P0 hc hH.2.1 (hF i) (hFlc i).1 (hFlc i).2
    obtain ⟨hF2l, hF2s⟩ := sndAverage_locallyConstant_compactSupport g v h e he hes μ0 ψ0 P0 hc hH.2.1 _ hF1l hF1s
    obtain ⟨U, hUo, hUc, hU⟩ := level_of g v h e he hes _ hF2l hF2s
    exact ⟨⟨U, hUo, hUc⟩, hU⟩
  choose Ui hUi using hlev
  have inter : ∀ i j, ∃ U : ιU, (∀ y, ∀ u ∈ U.1, av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 (hF i)) (y * u) =
      av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 (hF i)) y) ∧ (∀ y, ∀ u ∈ U.1, av2 g v h e μ0 ψ0
      (av1 g v h e μ0 ψ0 (hF j)) (y * u) = av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 (hF j)) y) := fun i j => by
    refine ⟨⟨(Ui i).1 ⊓ (Ui j).1, ?_, ?_⟩, fun y u hu => hUi i y u hu.1, fun y u hu => hUi j y u hu.2⟩
    · rw [Subgroup.coe_inf]; exact (Ui i).2.1.inter (Ui j).2.1
    · rw [Subgroup.coe_inf]
      exact (Ui i).2.2.inter_right (Subgroup.isClosed_of_isOpen _ (Ui j).2.1)
  refine ⟨?_, W₁, W₂, hW₁, hW₂, hS₁, hS₂, hl₁, hl₂, ?_⟩
  · exact if hex : ∃ i, I i ≠ 0 then cU (Ui hex.choose) else 0
  intro i
  by_cases hex : ∃ i, I i ≠ 0
  · rw [dif_pos hex]
    set i₀ := hex.choose
    have hi₀ : I i₀ ≠ 0 := hex.choose_spec
    by_cases hIi : I i = 0
    · show K' (hF i) = _ * I i
      rw [key i (Ui i) (hUi i), hIi, mul_zero, mul_zero]
    · obtain ⟨U, hU₀, hUi'⟩ := inter i₀ i
      have a1 := key i₀ U hU₀
      have a2 := key i₀ (Ui i₀) (hUi i₀)
      have hcc : cU U = cU (Ui i₀) := mul_right_cancel₀ hi₀ (a1.symm.trans a2)
      show K' (hF i) = _ * I i
      rw [key i U hUi', hcc]
  · simp only [not_exists, not_not] at hex
    show K' (hF i) = _ * I i
    rw [key i (Ui i) (hUi i), hex i, mul_zero, mul_zero]
end glob
end ArtinGaloisProofs.SplitPairEmbedding
