import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.ExponentialEvaluation
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Polynomials
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.TrivialBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.MeanHolomorphy
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.BoxDensity
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.PointEvaluation
import Gln.ArtinConjecture.GaloisFields.Analysis.ContourShifts.CutoffContourIntegral
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.RectangleResidue
import Gln.ArtinConjecture.GaloisFields.LFunctions.Continuation.Symmetries
set_option autoImplicit false

theorem ArtinGalois.MeanValueTheory.basicEstimates_holds : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction :=
  have hM : ArtinGalois.MeanValueSeriesProperties.Mono := ArtinGalois.MeanValueTheory.mono_holds
  have hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties := ArtinGalois.MeanValueTheory.exponentialEvaluation_holds
  have hP : ArtinGalois.MeanValueSeriesProperties.Poly := ArtinGalois.MeanValueTheory.poly_holds hM
  have hA : ArtinGalois.MeanValueSeriesProperties.MeanValueBasicProperties :=
    ⟨hM, hX, hP, ArtinGalois.MeanValueTheory.triv_holds hM hX, ArtinGalois.MeanValueTheory.mean_holds hM hP, ArtinGalois.MeanValueTheory.nu_holds,
      ArtinGalois.MeanValueTheory.point_holds hP⟩
  ⟨hA, ArtinGalois.MeanValueTheory.exponentialIdentityReduction_holds hM hX, ArtinGalois.MeanValueTheory.cutInt_holds ArtinGalois.MeanValueTheory.cutKernelClaim_holds, ArtinGalois.MeanValueTheory.vShift_holds,
    ArtinGalois.MeanValueTheory.symm_holds hM, ArtinGalois.MeanValueTheory.tameDataBoundReduction_holds hM, ArtinGalois.MeanValueTheory.cutExponentialReduction_holds hM⟩
