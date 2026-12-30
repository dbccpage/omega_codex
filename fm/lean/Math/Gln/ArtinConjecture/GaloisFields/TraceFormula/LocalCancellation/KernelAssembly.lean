import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.OneSliceClass
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.TotalVariation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem mkGlobF (hTr : Tree) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) (hTM : TrMeas) (hFO : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (hXM : IsobaricDataBorel) (uniformSliceProperty : SMa')
    (hSg : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces) (hLB : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB) (hLM : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.LiftM) (hTV : ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation.TotalVariationIndepOfPlaces)
    (spectralMeasure_kernel : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.ExistsSpectralDensities) {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (hr : 0 < r) (Z : Fix k r) :
    Nonempty (GlobalRankProperties Z) := by
  obtain ⟨jS, hS⟩ := hSg hTr hNP hTM hFO hXM uniformSliceProperty k r Z hr
  obtain ⟨jA, CA, hA⟩ := uniformSliceProperty k r Z hr
  obtain ⟨CL, hL⟩ := hLB hTr hNP hTM hFO hXM uniformSliceProperty k r
  obtain ⟨jT, hT⟩ := hTV hTr hNP hTM hFO hXM uniformSliceProperty k r Z hr
  obtain ⟨jM, hM⟩ := spectralMeasure_kernel uniformSliceProperty k r Z hr
  exact ⟨⟨jS, hS, jA, CA, hA, CL, fun Sg m π S x hm hX F hF => hL Sg m π S x hm hX F hF, hLM k, jT, hT, jM, hM⟩⟩

theorem pre7_and (B₁ B₂ : B7) (H₁ : ForLargeUniformSystems B₁) (H₂ : ForLargeUniformSystems B₂) :
    ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r =>
      B₁ k k' L K hS T gc g R n O κ Tw S M r ∧ B₂ k k' L K hS T gc g R n O κ Tw S M r := by
  intro k _ _ k' L K _ _ hS T gc hb g R
  obtain ⟨n₁, h₁⟩ := H₁ k k' L K hS T gc hb g R
  obtain ⟨n₂, h₂⟩ := H₂ k k' L K hS T gc hb g R
  refine ⟨max n₁ n₂, fun n hn O => ?_⟩
  obtain ⟨M₁, h₁⟩ := h₁ n (le_of_max_le_left hn) O
  obtain ⟨M₂, h₂⟩ := h₂ n (le_of_max_le_right hn) O
  refine ⟨max M₁ M₂, fun M₀ hM => ?_⟩
  obtain ⟨κ₁, h₁⟩ := h₁ M₀ (le_of_max_le_left hM)
  obtain ⟨κ₂, h₂⟩ := h₂ M₀ (le_of_max_le_right hM)
  exact ⟨max κ₁ κ₂, fun κ hκ Tw hTw S M hU hM1 hM2 r hr =>
    ⟨h₁ κ (le_of_max_le_left hκ) Tw hTw S M hU hM1 hM2 r hr, h₂ κ (le_of_max_le_right hκ) Tw hTw S M hU hM1 hM2 r hr⟩⟩

def YFactP : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm →
  ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary → SliceN' → SMa' →
  MeasurableDensitySpectralMeasure → TrMeas → TrEx → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc →
  ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ r', r = r' + 1 → SliceFactorisationAtPlace T gc g n O κ Tw S M r'

def ConditionalLocalCancellation : Prop := SMb' → WeilDeligneDictionary.Checks → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.BoundedLocalVariation

theorem head_of (hFP : YFactP) (hRg : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.Reg) (hBL : ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc) (hTD : ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3)
    (hPE : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists) (hHP : ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx) (hKS : ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.KSpecS) (hKI : ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.KSpecI)
    (hDX : ArtinGalois.AutomorphicHeckeAnalysis.ConditionalGenericData.DataX2) (hPC : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents) (hLM : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.LiftM) (hTV : ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation.TotalVariationIndepOfPlaces)
    (spectralMeasure_kernel : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.ExistsSpectralDensities) : ConditionalLocalCancellation := by
  intro hSMb hCk
  unfold ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.BoundedLocalVariation
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  unfold ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.BoundedLocalFactorComparison
  refine pre7_big _ _ ?_ (pre7_and _ _ (hFP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
    (hRg h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20))
  intro k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r hRn hr hk
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨Gf⟩ := mkGlobF h8 h9 h16 h3 h4 h14 h1 h2 hLM hTV spectralMeasure_kernel (r := r' + 1) (Nat.succ_pos r') (g.Z (r' + 1))
  exact boundedLocalFactorComparison_of_crossIdentity (crossIdentity_of_globalKernel h11 h12 (by omega) (globalKernel_of_globalSliceKernel (kerS_of T gc g n O κ Tw S M r' (by omega) Gf
    (hk.1 r' rfl) (hk.2 r' rfl) h18 hBL hTD hPE hHP hKS hKI hDX h8 hCk hPC h20)))

end ArtinGaloisProofs.SliceClassKernel
