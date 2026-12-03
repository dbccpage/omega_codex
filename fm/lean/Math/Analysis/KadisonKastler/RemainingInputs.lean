import Analysis.KadisonKastler.UniversalStability
import Analysis.KadisonKastler.TomiyamaField
import Analysis.KadisonKastler.FiniteType
import Analysis.KadisonKastler.RegularLocalizationReconstruction
import Analysis.KadisonKastler.SpectralCommutant
import Analysis.KadisonKastler.DiagonalDecomposition
import Analysis.KadisonKastler.ProperInfiniteProjectionCopies
import Analysis.KadisonKastler.VonNeumannSpectralCut
import Analysis.KadisonKastler.TypeIIIProjectionComparison
import Analysis.KadisonKastler.TwoRatioProductConstruction
import Analysis.KadisonKastler.PointedPowerProduct
import Analysis.KadisonKastler.KaplanskyDensity
import Analysis.KadisonKastler.TypeIInjectivity
import Analysis.KadisonKastler.InfiniteFactorProperInfiniteness
import Analysis.KadisonKastler.CentralAveragingLimit
import Analysis.KadisonKastler.ModularSpectralConstruction
import Analysis.KadisonKastler.FactorialCoreSourceType
import Analysis.KadisonKastler.HardyEvaluationConstruction
import Analysis.KadisonKastler.CentralPairConstruction
import Analysis.KadisonKastler.SimpleDerivationConstruction
import Analysis.KadisonKastler.BoundaryConstruction
import Analysis.KadisonKastler.MultiplicationCorrectionConstruction

namespace OAI

/-! # Conditional strong stability from expected matrix subfactors

Existence of an expected matrix subfactor implies universal strong stability.
The other hypotheses of the general stability criterion follow from the
constructed operator-algebraic results.
-/

namespace KadisonKastler

noncomputable section

universe u

/-- Existence of expected matrix subfactors in the absorbed type III₁ setting. -/
structure RemainingStabilityPublishedInputs : Prop where
  expected : PublishedExpectedMatrixSubfactor.{u}

/-- Expected matrix subfactors supply the hypotheses of the general stability criterion. -/
theorem RemainingStabilityPublishedInputs.toPublished
    (h : RemainingStabilityPublishedInputs.{u}) : UniversalStabilityPublishedInputs.{u} where
  finite := {
    boundary := publishedBoundary
    tomiyama := by
      intro H _ _ _ _ G D _ _ _ _ μ _
      exact publishedFieldTomiyama
    finiteType := fun H _ _ _ _ => publishedFiniteType }
  coreCommutant := publishedRegularCommutant
  realSpectral := publishedRealSpectralCommutant
  diagonal := publishedRealDiagonalDecomposition
  copies := publishedProperInfiniteProjectionCopies
  spectral := publishedVonNeumannSpectralCut
  comparison := publishedTypeIIIProjectionComparison
  sakai := publishedSimpleDerivationInner
  hardy := publishedHardyMultiplierEvaluation
  correction := fun H _ _ _ M => publishedMultiplicationCorrection M
  product := publishedTwoRatioProduct
  pointed := publishedPointedMatrixOperations
  modular := publishedModularSpectralResolution
  coreClassification := publishedFactorialModularCore
  kaplansky := publishedKaplanskyDensity
  expected := h.expected
  typeI := fun H _ _ _ _ => publishedTypeIInjectivity
  infiniteType := publishedInfiniteFactorProperlyInfinite
  central := publishedCentralPairDecomposition
  dixmier := fun H _ _ _ M => publishedDixmierAveraging M

/-- Expected matrix subfactors imply the universal stability statement.
Its tolerance precedes every representation. -/
theorem universal_strong_stability_of_remaining
    (h : RemainingStabilityPublishedInputs.{u}) : UniversalStrongStability.{u} :=
  universal_strong_stability_of_published h.toPublished

end

end KadisonKastler

end OAI
