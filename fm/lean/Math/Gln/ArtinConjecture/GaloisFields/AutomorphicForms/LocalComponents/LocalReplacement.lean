import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.FactorisedWhittaker
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.ColumnIntegralsVanish
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor ArtinGalois.AutomorphicHeckeAnalysis.Lo in
theorem ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceNonzeroVectors.repLoc2_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceNonzeroVectors.RepLoc2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceNonzeroVectors.RepLoc2
  intro k _ _ g n E₀ Tw i τ φ Wi Wf v h φ₀ σ W' hvE hIn hGE hFac hIM hne hMF hLoc hW'
  obtain ⟨f, hf, hφsp⟩ := hIn
  have hx₀ : ∃ x₀, (g.Z (2 * n + 1)).WhittakerCoefficientAt φ x₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨hfc, -⟩ := hf
    have hcf : RamanujanSelberg.IsCuspForm φ := ArtinGaloisProofs.WhittakerCoefficientInjective.isCuspForm_of_mem_span (by omega) hfc hφsp hne
    have hz := ArtinGaloisProofs.WhittakerCoefficientInjective.columnIntegral_eq_zero_of_whittaker_eq_zero (g.Z (2 * n + 1)) (ArtinGaloisProofs.B3span.continuous_of_mem_spanOfForm hφsp) (ArtinGaloisProofs.B3span.left_invariant_of_mem_spanOfForm hφsp)
      (ArtinGaloisProofs.B3span.bounded_of_mem_spanOfForm hφsp) hno
    have hΨ : ArtinGalois.F3G.IsAdeleClassAddChar (g.Z (2 * n + 1)).ψ := ⟨(g.Z _).cont, (g.Z _).triv⟩
    obtain ⟨x, hx⟩ := ArtinGalois.GlobalWhittakerIntegral.whittakerNeZeroOfFourierUniqueness_holds ⟨ArtinGalois.GlobalWhittakerIntegral.shearI_holds, ArtinGalois.GlobalWhittakerIntegral.linI_holds, ArtinGalois.GlobalWhittakerIntegral.adelicQuotientIntegralBasics_holds, ArtinGalois.GlobalWhittakerIntegral.cuspI_holds⟩
      ArtinGalois.GlobalWhittakerIntegral.fourier_uniqueness_holds _ (g.Z (2 * n + 1)).ψ hΨ (ArtinGalois.GlobalWhittakerIntegral.nonDeg_holds _ _ hΨ (g.Z _).ne) (2 * n + 1) φ hcf
    exact hx (hz x)
  have hw : (g.Qi v h).w ∈ ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation.FinitePlacesOver E₀ := by
    rw [(g.hi v h).1]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvE)
  have hWf := (hIM.1.2 v hvE).2 h φ₀ σ hMF hLoc
  obtain ⟨φ', h1, h2, h3⟩ := ArtinGaloisProofs.LocalReplacementOfFactors.gen (g.Z _) E₀ f φ hφsp Wi Wf _ hw σ _ (g.Qi v h).Dx.cont
    (g.Qi v h).Dx.ne hGE hIM.1.1 hFac hx₀ hWf W' hW'
  exact ⟨φ', ⟨f, hf, h1⟩, h2, h3⟩
