import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.SeparateInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

theorem leftCosetIndicator_mul {G : Type} [Group G] (U : Subgroup G) (y u : G) (hu : u ∈ U) :
    ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (y * u) = ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U y := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator; funext z
  have : (y * u)⁻¹ * z = u⁻¹ * (y⁻¹ * z) := by group
  rw [this, Subgroup.mul_mem_cancel_left U (U.inv_mem hu)]

theorem ker_lc {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G)
    (hU : IsOpen (U : Set G)) (L : (G → ℂ) →ₗ[ℂ] ℂ) : IsLocallyConstant fun y => L (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U y) :=
  lc_of_right (hU.mem_nhds U.one_mem) fun n hn y => by simp only [leftCosetIndicator_mul U y n hn]

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (hes : Continuous e.symm)

include he hes in
theorem small_GT (V : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) (hV : V ∈ 𝓝 1) :
    ∃ U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r), IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) ∧
      IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) ∧ (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) ⊆ V := by
  set Ψ := SplitContinuousMulEquiv g v h r e he hes
  have hW : Ψ ⁻¹' V ∈ 𝓝 (1 : (g.Qs v h).x.G r × (g.Qs v h).x.G r) := by
    refine Ψ.continuous.continuousAt.preimage_mem_nhds ?_
    show V ∈ 𝓝 (Psi g v h r e 1)
    rw [map_one]; exact hV
  have hW' : Ψ ⁻¹' V ∈ 𝓝 ((1 : (g.Qs v h).x.G r), (1 : (g.Qs v h).x.G r)) := hW
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hW'
  obtain ⟨J₁, hJ₁o, hJ₁c, hJ₁A⟩ := ArtinGaloisProofs.SpectralMeasureLocalStep.small_sub (x := (g.Qs v h).x) (n := r) A hA
  obtain ⟨J₂, hJ₂o, hJ₂c, hJ₂B⟩ := ArtinGaloisProofs.SpectralMeasureLocalStep.small_sub (x := (g.Qs v h).x) (n := r) B hB
  refine ⟨(J₁.prod J₂).map (Ψ : (g.Qs v h).x.G r × (g.Qs v h).x.G r →* GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r), ?_, ?_, ?_⟩
  · rw [Subgroup.coe_map, Subgroup.coe_prod]
    exact Ψ.toHomeomorph.isOpenMap _ (hJ₁o.prod hJ₂o)
  · rw [Subgroup.coe_map, Subgroup.coe_prod]
    exact (hJ₁c.prod hJ₂c).image Ψ.continuous
  · rw [Subgroup.coe_map, Subgroup.coe_prod]
    rintro _ ⟨p, hp, rfl⟩
    exact hAB ⟨hJ₁A hp.1, hJ₂B hp.2⟩

include he hes in
theorem level_of (F : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (hF : IsLocallyConstant F) (hs : HasCompactSupport F) :
    ∃ U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r), IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) ∧
      IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) ∧ ∀ y, ∀ u ∈ U, F (y * u) = F y := by
  obtain ⟨V, hV, hVF⟩ := lc_right hF hs
  obtain ⟨U, hUo, hUc, hUV⟩ := small_GT g v h e he hes V hV
  exact ⟨U, hUo, hUc, fun y u hu => hVF u (hUV hu) y⟩

theorem iteratedAverage_splitEmbed (μ0 : Measure ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ)
    (kf : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (c₁ c₂ : (g.Qs v h).x.G r) :
    bv1 g v h e μ0 ψ0 (bv2 g v h e μ0 ψ0 kf) (splitPlacePoint g v h e c₁ c₂) =
      characterAverageTwoVariables μ0 ψ0 (fun g => (ψ0 g)⁻¹) (fun a b => kf (splitPlacePoint g v h e a b)) c₁ c₂ := by
  have key : ∀ p q, splitPlacePoint g v h e c₁ c₂ * splitPlacePoint g v h e p 1 * splitPlacePoint g v h e 1 q = splitPlacePoint g v h e (c₁ * p) (c₂ * q) :=
    fun p q => by rw [← splitEmbed_mul, ← splitEmbed_mul, mul_one, mul_one]
  simp only [bv1, bv2, characterAverageTwoVariables, characterAverageSubgroup, key]

include he hes in
theorem continuous_sndAverage (μ0 : Measure ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ) (P0 : Subgroup ((g.Qs v h).x.G r))
    (hc : IsCompact (P0 : Set ((g.Qs v h).x.G r))) (hψc : Continuous ψ0) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
    (hH : IsHaarProbabilityOnSubgroup P0 μ0) (kf : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (hk : Continuous kf) :
    Continuous (bv2 g v h e μ0 ψ0 kf) := by
  obtain ⟨hprob, hnull, -, -⟩ := hH
  have hae : ∀ᵐ p ∂μ0, p ∈ P0 := by rw [ae_iff]; exact hnull
  have hr : μ0.restrict (P0 : Set ((g.Qs v h).x.G r)) = μ0 :=
    Measure.restrict_eq_self_of_ae_mem hae
  have hfc : Continuous (fun p : (g.Qs v h).x.G r => (splitPlacePoint g v h e 1 p)⁻¹) :=
      ((continuous_splitEmbed g v h e he hes).comp (continuous_const.prodMk continuous_id)).inv
  have h2 : Continuous (fun p : (g.Qs v h).x.G r => ((splitPlacePoint g v h e 1 p)⁻¹)⁻¹) := continuous_inv.comp hfc
  have hf : Continuous (fun q : (g.Qs v h).x.G r => splitPlacePoint g v h e 1 q) := by simpa only [inv_inv] using h2
  have hT := continuous_parametric_integral_of_continuous (μ := μ0)
    (f := fun y q => (starRingEnd ℂ) (ψ0 q) * kf (y * splitPlacePoint g v h e 1 q))
    ((Complex.continuous_conj.comp (hψc.comp continuous_snd)).mul
      (hk.comp (continuous_fst.mul (hf.comp continuous_snd)))) hc
  rw [hr] at hT
  have e1 : bv2 g v h e μ0 ψ0 kf = fun y => ∫ q, (starRingEnd ℂ) (ψ0 q) * kf (y * splitPlacePoint g v h e 1 q) ∂μ0 := by
    funext y; unfold bv2
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [inv_eq_conj _ (hn p hp)]
  rw [e1]; exact hT
end glob
end ArtinGaloisProofs.SplitPairEmbedding
