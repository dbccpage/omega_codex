import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzCocycleTransfer.StandardDatum
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

theorem ArtinAllFieldsProofs.Z.X.headTransfer_holds : ArtinAllFieldsProofs.Z.X.HeadTransfer := by
  unfold ArtinAllFieldsProofs.Z.X.HeadTransfer
  intro hFacts hBases hPt hFixedPointSumPushforward hCfg hMet hMove hGau hLin hBoxes hFt hPoly hUnit
  intro p _ ι E _ _ ιE hs K _ _ _
  obtain ⟨j, rfl⟩ := hs.alg
  obtain ⟨hcm, unr, type, hm⟩ := hFacts p j E ιE hs
  exact ArtinAllFieldsLemmas.CoboundaryLinearity.core (X := ArtinAllFieldsProofs.Z.X.cm j E ιE hs.odd hcm unr type) hs ⟨rfl, rfl, rfl⟩ (hm hs.odd)
    (ArtinSoluble.Z.K.katzCocycle _ (hm hs.odd)) hBases hPt hFixedPointSumPushforward hCfg hMet hMove hGau hLin hBoxes hFt hPoly hUnit K
