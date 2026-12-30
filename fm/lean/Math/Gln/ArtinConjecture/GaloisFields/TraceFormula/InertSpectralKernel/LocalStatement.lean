import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertSpectralKernel.AverageAlmostEverywhere
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertKernelAdjoint
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.InertLocalGlobalComparison

variable {k : Fld} [NumberField k] [IsCMField k]

theorem loc_main (hAvg : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.InvariantSumOfCosetIndicators) (hAdj : LocAdjP) (hLSP : MirabolicAverageSpecial) (hSpectralMeasureExists : ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic.SpecialVectorExistsMirabolic)
    (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (r' : ℕ)
    (σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1)) (hgen : σ'.Generic)
    (L : (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ)
    (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) [μ.IsHaarMeasure]
    (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (P0 : Subgroup ((g.Qi v h).x.G (r' + 1)))
    (ψ0 : (g.Qi v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qi v h).x.G (r' + 1)))
    (hPc : IsCompactMirabolicDatum (g.Qi v h).Dx.ψ V₀ P0 ψ0) (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (hWh : ∀ U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)), IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) →
      IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) →
      (fun a => L (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (E g v h (r' + 1) a))) ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹)
    (ι : Type) (hF : ι → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ)
    (hFlc : ∀ i, IsLocallyConstant (hF i) ∧ HasCompactSupport (hF i))
    (hx2 : ∀ i, L (hF i) = L (inertMirabolicAverage₂ g v h μ0 ψ0 (hF i))) :
    ∃ (C : ℂ) (W' : (g.Qi v h).x.G (r' + 1) → ℂ), W' ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹ ∧
      SpecialD (g.Qi v h).Dx V₀ W' ∧ IsLocallyConstant W' ∧
      ∀ i, L (hF i) = C * ∫ y, hF i y * W' (y ⟨_, inert_place_mem_placesAbove g v h⟩) ∂μ := by
  obtain ⟨hHaar, hRi⟩ := map_isHaarMeasure_and_isMulRightInvariant g v h (r' + 1) μ
  have hPc' := hPc
  obtain ⟨hcpt, hO, hV0, hdec, hψ0c, hmul, hn1, hU, hκ, hsupp⟩ := hPc'
  set μG := μ.map (E g v h (r' + 1)).symm with hμG
  set FU : Subgroup ((g.Qi v h).x.G (r' + 1)) → (g.Qi v h).x.G (r' + 1) → ℂ :=
    fun U => characterAverageSubgroup μ0 ψ0 (NormalizedLevelWhittaker g v h L μ U) with hFU
  have hWt : ∀ U : Subgroup ((g.Qi v h).x.G (r' + 1)), IsOpen (U : Set ((g.Qi v h).x.G (r' + 1))) → IsCompact (U : Set ((g.Qi v h).x.G (r' + 1))) →
      NormalizedLevelWhittaker g v h L μ U ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹ := fun U hUo hUc =>
    ArtinGaloisProofs.SplitMirabolicAverage.const_mul_mem_whittaker (hWh _ (isOpen_map_inertEquiv g v h U hUo) (isCompact_map_inertEquiv g v h U hUc)) _
  have hFmem : ∀ U : Subgroup ((g.Qi v h).x.G (r' + 1)), IsOpen (U : Set ((g.Qi v h).x.G (r' + 1))) → IsCompact (U : Set ((g.Qi v h).x.G (r' + 1))) →
      FU U ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹ := fun U hUo hUc =>
    ArtinGaloisProofs.InertMirabolicAverage.mirabolicAverage_mem_whittaker_inv _ (hWt U hUo hUc) P0 hcpt ψ0 hψ0c hn1 μ0 hH
  have hFr : ∀ U : Subgroup ((g.Qi v h).x.G (r' + 1)), IsOpen (U : Set ((g.Qi v h).x.G (r' + 1))) → IsCompact (U : Set ((g.Qi v h).x.G (r' + 1))) →
      ∀ a, ∀ p ∈ P0, FU U (a * p) = (ψ0 p)⁻¹ * FU U a := fun U hUo hUc a p hp =>
    ArtinGaloisProofs.InertMirabolicAverage.mirabolicAverage_whittaker_mul_right _ (hWt U hUo hUc) P0 ψ0 hψ0c hmul hn1 μ0 hH a p hp
  have hform : ∀ U : Subgroup ((g.Qi v h).x.G (r' + 1)), IsOpen (U : Set ((g.Qi v h).x.G (r' + 1))) → IsCompact (U : Set ((g.Qi v h).x.G (r' + 1))) →
      (∀ p ∈ P0, ∀ u ∈ U, p⁻¹ * u * p ∈ U) → ∀ hE : (g.Qi v h).x.G (r' + 1) → ℂ, IsLocallyConstant hE →
      HasCompactSupport hE → (∀ y, ∀ u ∈ U, hE (y * u) = hE y) →
      L (fun y => characterAverageAdjoint μ0 ψ0 hE ((E g v h (r' + 1)).symm y)) = ∫ a, hE a * FU U a ∂μG :=
    fun U hUo hUc hN hE hlc hcs hinv =>
      loc_formula hAvg hAdj g v h r' σ' L μ V₀ P0 ψ0 μ0 hPc hH hWh U hUo hUc hN hE hlc hcs hinv
  have hlev : ∀ i, ∀ O ∈ 𝓝 (1 : (g.Qi v h).x.G (r' + 1)), ∃ U : Subgroup ((g.Qi v h).x.G (r' + 1)),
      IsOpen (U : Set ((g.Qi v h).x.G (r' + 1))) ∧ IsCompact (U : Set ((g.Qi v h).x.G (r' + 1))) ∧ (U : Set ((g.Qi v h).x.G (r' + 1))) ⊆ O ∧ (∀ p ∈ P0, ∀ u ∈ U, p⁻¹ * u * p ∈ U) ∧
      L (hF i) = ∫ a, hF i (E g v h (r' + 1) a) * FU U a ∂μG := by
    intro i O hOn
    have hElc : IsLocallyConstant (fun a => hF i (E g v h (r' + 1) a)) :=
      (hFlc i).1.comp_continuous (E g v h (r' + 1)).continuous
    have hEcs : HasCompactSupport (fun a => hF i (E g v h (r' + 1) a)) :=
      (hFlc i).2.comp_homeomorph (E g v h (r' + 1)).toHomeomorph
    obtain ⟨V, hVo, hV⟩ := lc_level _ hElc hEcs
    obtain ⟨U, hUo, hUc, hUO, hN⟩ := good_sub P0 hcpt (O ∩ (V : Set ((g.Qi v h).x.G (r' + 1)))) (inter_mem hOn (hVo.mem_nhds V.one_mem))
    refine ⟨U, hUo, hUc, fun z hz => (hUO hz).1, hN, ?_⟩
    rw [hx2 i, inertMirabolicAverage_eq]
    exact hform U hUo hUc hN _ hElc hEcs fun y u hu => hV y u (hUO hu).2
  have htr : ∀ (i : ι) (W : (g.Qi v h).x.G (r' + 1) → ℂ),
      ∫ y, hF i y * W (y ⟨_, inert_place_mem_placesAbove g v h⟩) ∂μ = ∫ a, hF i (E g v h (r' + 1) a) * W a ∂μG := by
    intro i W
    rw [int_E g v h (r' + 1) μ]
    congr 1; funext a
    rw [E_at]
  have := hHaar
  by_cases hz : ∀ U : Subgroup ((g.Qi v h).x.G (r' + 1)), IsOpen (U : Set ((g.Qi v h).x.G (r' + 1))) →
      IsCompact (U : Set ((g.Qi v h).x.G (r' + 1))) → FU U = 0
  · obtain ⟨W', hW'm, hW'sp⟩ := hSpectralMeasureExists _ (g.Qi v h).Dx r' V₀ P0 ψ0 hPc σ' hgen
    refine ⟨0, W', hW'm, hW'sp, ArtinGaloisProofs.SupercuspidalFixedPlace.isLocallyConstant_of_mem_whittakerModel hW'm, fun i => ?_⟩
    obtain ⟨U, hUo, hUc, -, -, hi⟩ := hlev i Set.univ Filter.univ_mem
    rw [hi, hz U hUo hUc]; simp
  · push Not at hz
    obtain ⟨U₀, hU₀o, hU₀c, hF0⟩ := hz
    have hR1 : FU U₀ 1 ≠ 0 := fun h1 =>
      hF0 (eqv_zero _ hPc σ' hgen _ (hFmem U₀ hU₀o hU₀c) (hFr U₀ hU₀o hU₀c) h1)
    obtain hzero | ⟨C0, W'', hW''m, hW''sp, hRW⟩ :=
      hLSP _ (g.Qi v h).Dx r' V₀ P0 ψ0 hPc μ0 hH σ' hgen _ (hWt U₀ hU₀o hU₀c)
    · exact absurd hzero hF0
    have hRW' : FU U₀ = C0 • W'' := hRW
    have hRlc : IsLocallyConstant (FU U₀) := ArtinGaloisProofs.SupercuspidalFixedPlace.isLocallyConstant_of_mem_whittakerModel (hFmem U₀ hU₀o hU₀c)
    have hRn : {a | FU U₀ a = FU U₀ 1} ∈ 𝓝 (1 : (g.Qi v h).x.G (r' + 1)) :=
      (hRlc.isOpen_fiber (FU U₀ 1)).mem_nhds rfl
    obtain ⟨Us, hUso, hUsc, hUsR, hNs⟩ := good_sub P0 hcpt _ hRn
    set t : (g.Qi v h).x.G (r' + 1) → ℂ := (Us : Set ((g.Qi v h).x.G (r' + 1))).indicator 1 with ht
    have htinv : ∀ y, ∀ u ∈ Us, t (y * u) = t y := by
      intro y u hu
      simp only [ht, Set.indicator, SetLike.mem_coe]
      by_cases hy : y ∈ Us
      · rw [if_pos (Us.mul_mem hy hu), if_pos hy]; rfl
      · rw [if_neg (fun hm => hy (by simpa using Us.mul_mem hm (Us.inv_mem hu))), if_neg hy]
    have htlc : IsLocallyConstant t := lc_of_inv t Us hUso htinv
    have htcs : HasCompactSupport t := HasCompactSupport.intro hUsc fun y hy => by simp [ht, hy]
    have hμpos : 0 < (μG (Us : Set ((g.Qi v h).x.G (r' + 1)))).toReal :=
      ENNReal.toReal_pos (hUso.measure_pos μG ⟨1, Us.one_mem⟩).ne' hUsc.measure_lt_top.ne
    have htR : ∫ a, t a * FU U₀ a ∂μG = (μG (Us : Set ((g.Qi v h).x.G (r' + 1)))).toReal * FU U₀ 1 := by
      rw [ht, ind_mul, integral_indicator hUso.measurableSet,
        setIntegral_congr_fun hUso.measurableSet (fun a ha => (hUsR ha : FU U₀ a = FU U₀ 1)), setIntegral_const]
      simp [Measure.real_def]
    have htR0 : ∫ a, t a * FU U₀ a ∂μG ≠ 0 := by
      rw [htR]; exact mul_ne_zero (by exact_mod_cast hμpos.ne') hR1
    have hprop : ∀ U : Subgroup ((g.Qi v h).x.G (r' + 1)), IsOpen (U : Set ((g.Qi v h).x.G (r' + 1))) →
        IsCompact (U : Set ((g.Qi v h).x.G (r' + 1))) → FU U = (FU U 1 / FU U₀ 1) • FU U₀ := fun U hUo hUc =>
      uniq _ hPc σ' hgen _ _ (hFmem U hUo hUc) (hFmem U₀ hU₀o hU₀c) (hFr U hUo hUc) (hFr U₀ hU₀o hU₀c) hR1
    have e3 : ∀ c : ℂ, ∫ a, t a * (c * FU U₀ a) ∂μG = c * ∫ a, t a * FU U₀ a ∂μG := fun c => by
      rw [← integral_const_mul]; congr 1; funext a; ring
    have hcU : ∀ U : Subgroup ((g.Qi v h).x.G (r' + 1)), IsOpen (U : Set ((g.Qi v h).x.G (r' + 1))) →
        IsCompact (U : Set ((g.Qi v h).x.G (r' + 1))) → (∀ p ∈ P0, ∀ u ∈ U, p⁻¹ * u * p ∈ U) → U ≤ Us →
        FU U 1 / FU U₀ 1 = FU Us 1 / FU U₀ 1 := by
      intro U hUo hUc hN hle
      have e1 := hform Us hUso hUsc hNs t htlc htcs htinv
      have e2 := hform U hUo hUc hN t htlc htcs (fun y u hu => htinv y u (hle hu))
      rw [e1] at e2
      have e4 : ∫ a, t a * FU Us a ∂μG = (FU Us 1 / FU U₀ 1) * ∫ a, t a * FU U₀ a ∂μG := by
        rw [← e3]; congr 1; funext a; nth_rewrite 1 [hprop Us hUso hUsc]; simp only [Pi.smul_apply, smul_eq_mul]
      have e5 : ∫ a, t a * FU U a ∂μG = (FU U 1 / FU U₀ 1) * ∫ a, t a * FU U₀ a ∂μG := by
        rw [← e3]; congr 1; funext a; nth_rewrite 1 [hprop U hUo hUc]; simp only [Pi.smul_apply, smul_eq_mul]
      rw [e4, e5] at e2
      exact (mul_right_cancel₀ htR0 e2).symm
    refine ⟨FU Us 1 / FU U₀ 1 * C0, W'', hW''m, hW''sp, ArtinGaloisProofs.SupercuspidalFixedPlace.isLocallyConstant_of_mem_whittakerModel hW''m, fun i => ?_⟩
    obtain ⟨U, hUo, hUc, hUs, hN, hi⟩ := hlev i (Us : Set ((g.Qi v h).x.G (r' + 1))) (hUso.mem_nhds Us.one_mem)
    have hc := hcU U hUo hUc hN hUs
    rw [hi, htr i W'', ← hc, ← integral_const_mul]
    congr 1; funext a
    nth_rewrite 1 [hprop U hUo hUc]
    rw [hRW']
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
end ArtinGaloisProofs.InertKernelAdjoint
