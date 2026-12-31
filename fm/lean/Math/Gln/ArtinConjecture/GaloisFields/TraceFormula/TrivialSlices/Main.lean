import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.Assembly
import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.HybridSize
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.L10.xTriv_holds : ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemAgreementOfTransport := by
  intro hSg hFO hXM hTr hNP hSl uniformSliceProperty hTM hC hPsi hUni hMix
  exact ArtinGaloisProofs.TrivialSliceTruncatedMeasures.trivialSlices_of_inputs hSg hFO hXM hTr hNP hSl uniformSliceProperty hTM hC hMix

theorem ArtinGalois.AutomorphicHeckeAnalysis.L10.xMix_holds : ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemMixSizeOfConjugation := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemMixSizeOfConjugation
  exact ArtinGaloisProofs.TrivialSliceTruncatedMeasures.xMix_main
