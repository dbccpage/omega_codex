import Gln.ArtinConjecture.GaloisFields.TraceFormula.SizedCancellation.SliceKernel
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.Main
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SpectralKernelUniformIndex
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SizedSliceKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGaloisProofs.SliceClassKernel

theorem exists_sobolev_order_bound (hTr : Tree) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) (hTM : TrMeas) (hFO : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (hXM : IsobaricDataBorel) (uniformSliceProperty : SMa')
    (hSg : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces) (hLB : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB) (hLM : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.LiftM) (hTV : ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation.TotalVariationIndepOfPlaces)
    (spectralMeasure_kernel : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.ExistsSpectralDensities) (hKS : ArtinGalois.AutomorphicHeckeAnalysis.L13.KSpecS6) (hKI : ArtinGalois.AutomorphicHeckeAnalysis.L13.KSpecI6)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) :
    ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ r', r = r' + 1 →
      ∃ Gf : GlobalRankProperties (g.Z (r' + 1)), (Gf.jS : ℝ) ≤ M ∧ (Gf.jA : ℝ) ≤ M ∧ (Gf.jT : ℝ) ≤ M ∧ (Gf.jM : ℝ) ≤ M ∧
        SplitSpectralKernelSobolev g r' M rr ∧ InertSpectralKernelSobolev g r' M rr := by
  intro k _ _ k' L K _ _ hS T gc hb g R
  have key : ∀ r' : ℕ, ∃ J : ℕ, ∃ Gf : GlobalRankProperties (g.Z (r' + 1)), Gf.jS ≤ J ∧ Gf.jA ≤ J ∧ Gf.jT ≤ J ∧ Gf.jM ≤ J ∧
      ∀ M : ℝ, (J : ℝ) ≤ M → SplitSpectralKernelSobolev g r' M rr ∧ InertSpectralKernelSobolev g r' M rr := by
    intro r'
    obtain ⟨Gf⟩ := mkGlobF hTr hNP hTM hFO hXM uniformSliceProperty hSg hLB hLM hTV spectralMeasure_kernel (r := r' + 1) (Nat.succ_pos r') (g.Z (r' + 1))
    obtain ⟨j₁, h₁⟩ := hKS k g r' a ε rr hL
    obtain ⟨j₂, h₂⟩ := hKI k g r' a ε rr hL
    refine ⟨Gf.jS + Gf.jA + Gf.jT + Gf.jM + j₁ + j₂, Gf, by omega, by omega, by omega, by omega,
      fun M hM => ⟨?_, ?_⟩⟩
    · intro v h S₀ h₀ hH
      exact h₁ v h S₀ h₀ fun j hj => hH j (le_trans (by exact_mod_cast (by omega : j ≤ Gf.jS + Gf.jA + Gf.jT + Gf.jM + j₁ + j₂)) hM)
    · intro v h S₀ h₀ hH
      exact h₂ v h S₀ h₀ fun j hj => hH j (le_trans (by exact_mod_cast (by omega : j ≤ Gf.jS + Gf.jA + Gf.jT + Gf.jM + j₁ + j₂)) hM)
  choose J Gf hJ using key
  refine ⟨0, fun n _ O => ⟨∑ i ∈ Finset.range (R + 1), (J i : ℝ), fun M₀ hM₀ => ⟨0, fun κ _ Tw _ S M _ hM1 _ r hr => ?_⟩⟩⟩
  intro r' hr'
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  have hle : (J r' : ℝ) ≤ M := by
    have h1 : (J r' : ℝ) ≤ ∑ i ∈ Finset.range (R + 1), (J i : ℝ) :=
      Finset.single_le_sum (f := fun i => (J i : ℝ)) (fun i _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
    linarith
  obtain ⟨a1, a2, a3, a4, a5⟩ := hJ r'
  exact ⟨Gf r', le_trans (by exact_mod_cast a1) hle, le_trans (by exact_mod_cast a2) hle,
    le_trans (by exact_mod_cast a3) hle, le_trans (by exact_mod_cast a4) hle, (a5 M hle).1, (a5 M hle).2⟩

end ArtinGaloisProofs.SizedSliceKernel

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGaloisProofs.SliceClassKernel ArtinGaloisProofs.SizedSliceKernel in
theorem ArtinGalois.AutomorphicHeckeAnalysis.L13.sizedKernelComparisonUniformIndex_holds : ArtinGalois.AutomorphicHeckeAnalysis.L13.SizedKernelComparisonUniformIndex := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L13.SizedKernelComparisonUniformIndex
  intro hHF hLS hLI hKS hKI hRg hBL hTD hPE hHP hKS6 hKI6 hDX hPC hLM hTV spectralMeasure_kernel hSMb hCk
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L13.SizedEpsilonComparison
  obtain ⟨a, ε, rr, hL⟩ := hDX.1
  have hB := exists_sobolev_order_bound h8 h9 h16 h3 h4 h14 h1 h2 hLM hTV spectralMeasure_kernel hKS6 hKI6 hL
  refine pre7_big _ _ ?_ (pre7_and _ _ (pre7_and _ _
    (yFactP_of hHF hLS hLI hKS hKI h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20) hRg) hB)
  intro k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r hRn hr hk
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨Gf, hjS, hjA, hjT, hjM, hKSM, hKIM⟩ := hk.2 r' rfl
  exact sizedEpsilonComparisonAtPlace_of_crossIdentity (sizedSliceCrossIdentity_of_sizedGlobalKernel h11 h12 (by omega) (kerG_of_sizedGlobalSliceKernel (sizedGlobalSliceKernel_of_factorisation T gc g n O κ Tw S M r' (by omega) Gf
    hjS hjA hjT hjM (hk.1.1 r' rfl) hk.1.2 h18 hBL hTD hPE hHP hDX h8 hCk hPC h20 a ε rr hL hKSM hKIM)))
