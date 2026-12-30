import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.AverageContinuity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.TensorFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (hes : Continuous e.symm)
  (P0 : Subgroup ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ) (μ0 : Measure ((g.Qs v h).x.G r))
  (hc : IsCompact (P0 : Set ((g.Qs v h).x.G r))) (hψc : Continuous ψ0)
  (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
  (hH : IsHaarProbabilityOnSubgroup P0 μ0)

include he hes hc hψc hmul hn hH in
theorem level_id (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) (hUo : IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)))
    (hUc : IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)))
    (L : (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) →ₗ[ℂ] ℂ) (hSA : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.InvariantSumOfCosetIndicators)
    (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (hf : IsLocallyConstant f) (hs : HasCompactSupport f)
    (hU : ∀ y, ∀ u ∈ U, av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 f) (y * u) = av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 f) y) :
    L (av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 f)) = ∫ y, f y * characterAverageTwoVariables μ0 ψ0 (fun g => (ψ0 g)⁻¹)
      (fun a b => L (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (splitPlacePoint g v h e a b)) / (μ U).toReal) (y (i1 g v h))
      (Matrix.GeneralLinearGroup.map e.toRingHom (y (i2 g v h))) ∂μ := by
  obtain ⟨hF1l, hF1s⟩ := fstAverage_locallyConstant_compactSupport g v h e he hes μ0 ψ0 P0 hc hH.2.1 f hf hs
  obtain ⟨hF2l, hF2s⟩ := sndAverage_locallyConstant_compactSupport g v h e he hes μ0 ψ0 P0 hc hH.2.1 _ hF1l hF1s
  have hSA' := hSA (↥k) r (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) U μ inferInstance hUo hUc L _ hF2s hU
  set kf : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ := fun y => L (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U y) / (μ U).toReal with hkf
  have hkc : Continuous kf := (ker_lc U hUo L).continuous.div_const _
  rw [← hSA']
  rw [adj2 g v h e he hes P0 ψ0 μ0 hc hψc hmul hn hH μ _ kf hF1l.continuous hF1s hkc]
  rw [adj1 g v h e he hes P0 ψ0 μ0 hc hψc hmul hn hH μ f _ hf.continuous hs
    (continuous_sndAverage g v h e he hes μ0 ψ0 P0 hc hψc hn hH kf hkc)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show f y * _ = f y * _
  congr 1
  calc bv1 g v h e μ0 ψ0 (bv2 g v h e μ0 ψ0 kf) y
      = bv1 g v h e μ0 ψ0 (bv2 g v h e μ0 ψ0 kf)
          (splitPlacePoint g v h e (y (i1 g v h)) (Matrix.GeneralLinearGroup.map e.toRingHom (y (i2 g v h)))) := by
        rw [y_eq]
    _ = _ := iteratedAverage_splitEmbed g v h e μ0 ψ0 kf _ _
end glob
end ArtinGaloisProofs.SplitPairEmbedding
