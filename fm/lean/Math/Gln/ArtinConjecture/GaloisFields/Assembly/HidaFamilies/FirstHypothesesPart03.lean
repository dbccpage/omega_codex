import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FirstHypotheses
set_option autoImplicit false
noncomputable section
open ArtinGalois.Fam

theorem ArtinGalois.Fam.FirstHypotheses.c_fam_holds : ArtinGalois.Fam.FirstHypotheses.C_fam := by
  intro hJ hK2 hAlg hPt hFrob hDet hSingle hCoef hRat
  intro _ up ins coefficientRingProperties₂ weightRingProperties₂ dense fake f0 l7b l8a f91 desc form ax2
  have hPCoef : HeckePolysInterpolate.CoefficientRingExists := hCoef ins coefficientRingProperties₂ weightRingProperties₂ f0 desc form (hRat ins desc form)
  exact hJ hK2 hAlg (hPt hFrob hDet hSingle) hPCoef up ins coefficientRingProperties₂ weightRingProperties₂ dense fake f0 l7b l8a f91 desc form ax2

theorem ArtinGalois.Fam.FirstHypotheses.c_val_holds : ArtinGalois.Fam.FirstHypotheses.C_val := by
  intro hJ hCore hEta hLoc hEv hFld hKCM hHk hTriv hCen hDLoc hVal hPow hHecke hSmallJ hSmallVal hPlacesReduceApart hOrd
  intro _ ins wt hk2 coefficientRingProperties₂ weightRingProperties₂ f0
  have hWeightMinusOneCharacterExists := hEta hLoc hEv
  have hNField := hFld hKCM (hHk hTriv hCen) hDLoc
  have hCharacterValuationAtAlmostAllPlaces := hVal hPow (hHecke hSmallJ hSmallVal) hPlacesReduceApart hOrd
  exact hJ (hCore hWeightMinusOneCharacterExists hNField hCharacterValuationAtAlmostAllPlaces ins wt) hk2 coefficientRingProperties₂ weightRingProperties₂ f0

theorem ArtinGalois.Fam.FirstHypotheses.c_loc_holds : ArtinGalois.Fam.FirstHypotheses.C_loc := by
  intro hJ hHk hExt hWk hAI hInd hWGal hPlacesAboveLocalDegrees hEmb hPlace hPartsDef4 hLocl hUnr hFrob hLocp hWt hEta hCC hRot
  have hLI := hInd hWGal (hEmb hPlace hPartsDef4) hPlacesAboveLocalDegrees
  intro _ ins weightRingProperties₂ f0 desc form
  exact hJ (hHk hExt) (hWk (hAI hLI)) (hLocl hUnr hLI hFrob) hLocp (hWt hEta hCC hRot) ins weightRingProperties₂ f0 desc form
