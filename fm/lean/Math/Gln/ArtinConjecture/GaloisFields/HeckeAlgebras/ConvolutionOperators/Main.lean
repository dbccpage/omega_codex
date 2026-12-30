import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ConvolutionOperators.OperatorExistence
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part03
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.OpenIdealHigherLevel
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.OpenIdealBaseLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical

theorem ArtinGalois.Fam.convOpR_holds : ArtinGalois.Fam.ConvOpR := by
  unfold ArtinGalois.Fam.ConvOpR ArtinGalois.Fam.ForAllLevelComparisonData
  intro B D c W0 n 𝔞 hp hk
  have hId0 := ArtinGaloisProofs.ResCorCochainOperators.openId0 hp hk
  have hId := ArtinGaloisProofs.ResCorCochainOperators.open_baseChange_ideal (n := n) hId0
  obtain ⟨cN, hN⟩ := ArtinGalois.Fam.levelActionOnCoefficientsExistsAllBases_holds B D c W0 n (ArtinGalois.Fam.bI D c n 𝔞) hId
  obtain ⟨c0, h0⟩ := ArtinGalois.Fam.levelActionOnCoefficientsExistsAllBases_holds B D c W0 0 𝔞 hId0
  refine ⟨max (max c0 cN) 1, fun cc hcc _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
  exact ArtinGaloisProofs.ConvolutionBiinvariantFunctions.main (show 1 ≤ cc by omega) (h0 cc (by omega)) (hN cc (by omega))
