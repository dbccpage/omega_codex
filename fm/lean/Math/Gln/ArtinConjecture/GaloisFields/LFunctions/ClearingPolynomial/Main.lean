import Gln.ArtinConjecture.GaloisFields.LFunctions.ClearingPolynomial.TrivialBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.ClearingPolynomial.PartitionOfUnity
set_option autoImplicit false

theorem ArtinGalois.MeanValueTheory.hankelEstimateOfClears_holds : ArtinGalois.MeanValueTheory.HankelEstimateOfClears := by
  unfold ArtinGalois.MeanValueTheory.HankelEstimateOfClears
  exact fun hT hP => ArtinGaloisProofs.ClearingSeriesProduct.hankelEstimateOfClears_holds₂ hT.1.1 hP

theorem ArtinGalois.MeanValueTheory.last_holds : ArtinGalois.MeanValueTheory.Last := by
  unfold ArtinGalois.MeanValueTheory.Last
  exact fun hT hC => ArtinGaloisProofs.ClearingSeriesProduct.last hT.1.1 hC
