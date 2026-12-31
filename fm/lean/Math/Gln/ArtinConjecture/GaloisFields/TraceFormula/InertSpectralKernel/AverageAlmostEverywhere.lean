import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertSpectralKernel.AverageFormula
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

theorem inertMirabolicAverage_locallyConstant_compactSupport (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r' : ℕ}
    (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (P0 : Subgroup ((g.Qi v h).x.G (r' + 1)))
    (ψ0 : (g.Qi v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qi v h).x.G (r' + 1)))
    (hPc : IsCompactMirabolicDatum (g.Qi v h).Dx.ψ V₀ P0 ψ0) (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (hT : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) (hlc : IsLocallyConstant hT) (hcs : HasCompactSupport hT) :
    IsLocallyConstant (inertMirabolicAverage₂ g v h μ0 ψ0 hT) ∧ HasCompactSupport (inertMirabolicAverage₂ g v h μ0 ψ0 hT) := by
  obtain ⟨hprob, hnull, -, -⟩ := id hH
  have hcpt : IsCompact (P0 : Set ((g.Qi v h).x.G (r' + 1))) := hPc.1
  rw [inertMirabolicAverage_eq]
  set hE : (g.Qi v h).x.G (r' + 1) → ℂ := fun a => hT (E g v h (r' + 1) a) with hhE
  have hElc : IsLocallyConstant hE := hlc.comp_continuous (E g v h (r' + 1)).continuous
  have hEcs : HasCompactSupport hE := hcs.comp_homeomorph (E g v h (r' + 1)).toHomeomorph
  obtain ⟨V, hVo, hV⟩ := lc_level hE hElc hEcs
  obtain ⟨U, hUo, -, hUV, hN⟩ := good_sub P0 hcpt (V : Set _) (hVo.mem_nhds V.one_mem)
  have hinvA : ∀ y, ∀ u ∈ U, characterAverageAdjoint μ0 ψ0 hE (y * u) = characterAverageAdjoint μ0 ψ0 hE y := fun y u hu =>
    int_right_inv hnull hN hE (fun y u hu => hV y u (hUV hu)) (fun p => (ψ0 p)⁻¹) y u hu
  refine ⟨?_, ?_⟩
  · exact (lc_of_inv _ U hUo fun a p hp => hinvA a p hp).comp_continuous (E g v h (r' + 1)).symm.continuous
  · exact (adj_supp hcpt hnull (fun p => (ψ0 p)⁻¹) hE hEcs).comp_homeomorph (E g v h (r' + 1)).symm.toHomeomorph

theorem ind_mul {X : Type} (s : Set X) (f : X → ℂ) : (fun x => s.indicator (1 : X → ℂ) x * f x) = s.indicator f := by
  funext x; by_cases hx : x ∈ s <;> simp [hx]

theorem ae_adj (uniformSliceProperty : SMa') (hRA : RightAvg) (hPsiC : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents)
    (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (r' : ℕ)
    (S₀ : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ)
    (hHyp : ∀ j, ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses (g.Z (r' + 1)) j S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀)
    (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (K : ArtinGalois.Pair.Dat k → (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hInt : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity (g.Z (r' + 1)) S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ ν₀ K)
    (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (P0 : Subgroup ((g.Qi v h).x.G (r' + 1)))
    (ψ0 : (g.Qi v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qi v h).x.G (r' + 1)))
    (hPc : IsCompactMirabolicDatum (g.Qi v h).Dx.ψ V₀ P0 ψ0) (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (hT : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) (hlc : IsLocallyConstant hT) (hcs : HasCompactSupport hT)
    (hinv : ∀ y (κ : (g.Qi v h).x.G (r' + 1)), κ ∈ P0 → κ.val ∈ V₀ → hT (y * inertPlacePoint g v h κ) = hT y) :
    ∀ᵐ x ∂ν₀, K x hT = K x (inertMirabolicAverage₂ g v h μ0 ψ0 hT) := by
  obtain ⟨hAlc, hAcs⟩ := inertMirabolicAverage_locallyConstant_compactSupport g v h V₀ P0 ψ0 μ0 hPc hH hT hlc hcs
  have hn : 0 < r' + 1 := Nat.succ_pos r'
  obtain ⟨jA, CA, hA⟩ := uniformSliceProperty k (r' + 1) (g.Z (r' + 1)) hn
  obtain ⟨jR, hR⟩ := hRA k (r' + 1) (g.Z (r' + 1)) hn
  obtain ⟨hTS, hUnr, hmeas, hjf, hcl, -⟩ := hHyp jA
  obtain ⟨-, -, -, -, hclR, -⟩ := hHyp jR
  obtain ⟨L1, B1, hL1, hB1, hI1, hLev1, hSob1, -⟩ := hcl hT hlc hcs
  obtain ⟨L2, B2, hL2, hB2, hI2, hIsRightInvariantTwoCochainOn, hSob2, -⟩ := hcl _ hAlc hAcs
  obtain ⟨⟨ν, d, hSM, -⟩, -⟩ := hA S₀ _ L1 B1 hUnr hI1 hL1 hLev1 hB1 hSob1
  obtain ⟨⟨ν', d', hSM', -⟩, -⟩ := hA S₀ _ L2 B2 hUnr hI2 hL2 hIsRightInvariantTwoCochainOn hB2 hSob2
  obtain ⟨hi1, he1⟩ := hInt hT hlc hcs ν d hSM
  obtain ⟨hi2, he2⟩ := hInt _ hAlc hAcs ν' d' hSM'
  have hψ : (g.Z (r' + 1)).ψl (g.Qi v h).w = (g.Qi v h).Dx.ψ := (hPsiC k g (r' + 1) v).2 h
  have hPc' : IsCompactMirabolicDatum ((g.Z (r' + 1)).ψl (g.Qi v h).w) V₀ P0 ψ0 := by
    rw [hψ]; exact hPc
  have hRe := hR S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ ⟨_, inert_place_mem_placesAbove g v h⟩ V₀ P0 ψ0 μ0 hT hTS hUnr hmeas hjf hPc' hH hlc hcs
    (fun y κ hκV hκP => by rw [update_mul_eq_mul_inertEmbed]; exact hinv y κ hκP hκV) hclR ν d ν' d' hSM hSM'
  have hall : ∀ F : ArtinGalois.Pair.Dat k → ℂ, IsBoundedMeasurable₃ F →
      ∫ x, F x * K x hT ∂ν₀ = ∫ x, F x * K x (inertMirabolicAverage₂ g v h μ0 ψ0 hT) ∂ν₀ := by
    intro F hF
    rw [← he1 F hF, ← he2 F hF]
    exact (hRe F hF).symm
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi1 hi2 fun s hs _ => ?_
  have hBM : IsBoundedMeasurable₃ (s.indicator (1 : ArtinGalois.Pair.Dat k → ℂ)) :=
    ⟨measurable_const.indicator hs, 1, fun x => by by_cases hx : x ∈ s <;> simp [hx]⟩
  have := hall _ hBM
  rw [ind_mul, ind_mul, integral_indicator hs, integral_indicator hs] at this
  exact this
end ArtinGaloisProofs.InertKernelAdjoint
