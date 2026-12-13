import Lake
open Lake DSL

package «aleph_mathlib_bridge» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

-- Register local imports explicitly so the build uses the audited source closure.
def projectionSources : Array Lean.Name :=
  #[
    `Analysis.KadisonKastler.Jordan,
    `Analysis.Matrix.Holder,
    `Analysis.Matrix.TensorMoment,
    `Geometry.WeakHessian.Calculus.DerivSinSubMul,
    `GroupTheory.CyclicSeries.Length,
    `GroupTheory.PolycyclicRecognition.Algebra.Abelian,
    `GroupTheory.PolycyclicRecognition.Algebra.BasisQuotientLifts,
    `GroupTheory.PolycyclicRecognition.Algebra.BilateralDifference,
    `GroupTheory.PolycyclicRecognition.Algebra.BracketWords,
    `GroupTheory.PolycyclicRecognition.Algebra.CharacteristicFiniteIndex,
    `GroupTheory.PolycyclicRecognition.Algebra.CofiberConnecting,
    `GroupTheory.PolycyclicRecognition.Algebra.CollinearDynkin,
    `GroupTheory.PolycyclicRecognition.Algebra.ComplexSquareLogarithm,
    `GroupTheory.PolycyclicRecognition.Algebra.ComplexificationRealForm,
    `GroupTheory.PolycyclicRecognition.Algebra.ConjugateCharacterLog,
    `GroupTheory.PolycyclicRecognition.Algebra.CyclicCoinvariants,
    `GroupTheory.PolycyclicRecognition.Algebra.CyclicQuotientSequence,
    `GroupTheory.PolycyclicRecognition.Algebra.DynkinInput,
    `GroupTheory.PolycyclicRecognition.Algebra.DynkinLocalParameters,
    `GroupTheory.PolycyclicRecognition.Algebra.DynkinWords,
    `GroupTheory.PolycyclicRecognition.Algebra.Extensions,
    `GroupTheory.PolycyclicRecognition.Algebra.FiniteBracketWords,
    `GroupTheory.PolycyclicRecognition.Algebra.FiniteCofiber,
    `GroupTheory.PolycyclicRecognition.Algebra.FiniteDimensionTorsionFree,
    `GroupTheory.PolycyclicRecognition.Algebra.FiniteFinsuppHom,
    `GroupTheory.PolycyclicRecognition.Algebra.FiniteGeneratedCharacterLog,
    `GroupTheory.PolycyclicRecognition.Algebra.FiniteInduction,
    `GroupTheory.PolycyclicRecognition.Algebra.FiniteRepresentationQuotients,
    `GroupTheory.PolycyclicRecognition.Algebra.FiniteRestriction,
    `GroupTheory.PolycyclicRecognition.Algebra.FiniteWordBases,
    `GroupTheory.PolycyclicRecognition.Algebra.FinsuppRepresentationModule,
    `GroupTheory.PolycyclicRecognition.Algebra.FreeAbelianLogarithm,
    `GroupTheory.PolycyclicRecognition.Algebra.InducedCyclicDifference,
    `GroupTheory.PolycyclicRecognition.Algebra.InducedTranslation,
    `GroupTheory.PolycyclicRecognition.Algebra.InductionSemilinear,
    `GroupTheory.PolycyclicRecognition.Algebra.InductionTrivial,
    `GroupTheory.PolycyclicRecognition.Algebra.InfiniteCyclicDifference,
    `GroupTheory.PolycyclicRecognition.Algebra.IntegerInducedTranslation,
    `GroupTheory.PolycyclicRecognition.Algebra.IntegerQuotientCoordinates,
    `GroupTheory.PolycyclicRecognition.Algebra.IntegerQuotientStructure,
    `GroupTheory.PolycyclicRecognition.Algebra.IntegerRegularCoordinates,
    `GroupTheory.PolycyclicRecognition.Algebra.Nilpotent,
    `GroupTheory.PolycyclicRecognition.Algebra.NormalInductionCoordinates,
    `GroupTheory.PolycyclicRecognition.Algebra.NormalInductionExact,
    `GroupTheory.PolycyclicRecognition.Algebra.NormalQuotientCoordinates,
    `GroupTheory.PolycyclicRecognition.Algebra.NormalizedWordBrackets,
    `GroupTheory.PolycyclicRecognition.Algebra.Polycyclic,
    `GroupTheory.PolycyclicRecognition.Algebra.PolycyclicFiniteGeneration,
    `GroupTheory.PolycyclicRecognition.Algebra.PolycyclicTorsionFree,
    `GroupTheory.PolycyclicRecognition.Algebra.PolynomialGroupLaws,
    `GroupTheory.PolycyclicRecognition.Algebra.RepCofiber,
    `GroupTheory.PolycyclicRecognition.Algebra.RestrictionEquivalence,
    `GroupTheory.PolycyclicRecognition.Algebra.SemisimpleSpectralOperator,
    `GroupTheory.PolycyclicRecognition.Algebra.SemisimpleSquareLog,
    `GroupTheory.PolycyclicRecognition.Algebra.Solvable,
    `GroupTheory.PolycyclicRecognition.Algebra.SpectralConjugation,
    `GroupTheory.PolycyclicRecognition.Algebra.SpectralLogValue,
    `GroupTheory.PolycyclicRecognition.Algebra.SpectralUnitGroup,
    `GroupTheory.PolycyclicRecognition.Algebra.TorsionFreeAbelianRank,
    `GroupTheory.PolycyclicRecognition.Algebra.TorsionFreeCyclicExtension,
    `GroupTheory.PolycyclicRecognition.Algebra.TwistedBilateralDifference,
    `GroupTheory.PolycyclicRecognition.Algebra.TwistedBilateralSequence,
    `GroupTheory.PolycyclicRecognition.Algebra.UnitParameterInverse,
    `GroupTheory.PolycyclicRecognition.Algebra.WordBasisCoordinates,
    `GroupTheory.PolycyclicRecognition.Algebra.WordExponents,
    `GroupTheory.PolycyclicRecognition.Analysis.CoarseEquivalence,
    `GroupTheory.PolycyclicRecognition.Analysis.ElementaryAmenable,
    `GroupTheory.PolycyclicRecognition.Analysis.FiniteIntegralRepresentations,
    `GroupTheory.PolycyclicRecognition.Analysis.IntegralFinsuppFunctor,
    `GroupTheory.PolycyclicRecognition.Analysis.InvariantIntegralCurve,
    `GroupTheory.PolycyclicRecognition.Analysis.MeanSubgroup,
    `GroupTheory.PolycyclicRecognition.Analysis.NilpotentBoxes,
    `GroupTheory.PolycyclicRecognition.Finiteness.BilateralCochainShift,
    `GroupTheory.PolycyclicRecognition.Finiteness.CochainSuccessor,
    `GroupTheory.PolycyclicRecognition.Finiteness.CofiberCochainSequence,
    `GroupTheory.PolycyclicRecognition.Finiteness.CofiberCohomology,
    `GroupTheory.PolycyclicRecognition.Finiteness.CofiberResolution,
    `GroupTheory.PolycyclicRecognition.Finiteness.CohomologicalFiniteness,
    `GroupTheory.PolycyclicRecognition.Finiteness.CokernelResolution,
    `GroupTheory.PolycyclicRecognition.Finiteness.ConjugationCochains,
    `GroupTheory.PolycyclicRecognition.Finiteness.CyclicExtensionFiniteness,
    `GroupTheory.PolycyclicRecognition.Finiteness.DualityEndgame,
    `GroupTheory.PolycyclicRecognition.Finiteness.FiniteDimensionCohomology,
    `GroupTheory.PolycyclicRecognition.Finiteness.FiniteResolutionTruncation,
    `GroupTheory.PolycyclicRecognition.Finiteness.FinsuppCohomology,
    `GroupTheory.PolycyclicRecognition.Finiteness.FreeAbelianDuality,
    `GroupTheory.PolycyclicRecognition.Finiteness.GroupIsoDuality,
    `GroupTheory.PolycyclicRecognition.Finiteness.GroupIsoFiniteness,
    `GroupTheory.PolycyclicRecognition.Finiteness.InducedCohomologyDifference,
    `GroupTheory.PolycyclicRecognition.Finiteness.InducedTranslationAugmentation,
    `GroupTheory.PolycyclicRecognition.Finiteness.InducedTranslationCochains,
    `GroupTheory.PolycyclicRecognition.Finiteness.InductionCochains,
    `GroupTheory.PolycyclicRecognition.Finiteness.InfiniteCyclicResolution,
    `GroupTheory.PolycyclicRecognition.Finiteness.IntegerExtensionDuality,
    `GroupTheory.PolycyclicRecognition.Finiteness.IntegerInducedCochains,
    `GroupTheory.PolycyclicRecognition.Finiteness.IntegralAugmentation,
    `GroupTheory.PolycyclicRecognition.Finiteness.NormalInductionDimension,
    `GroupTheory.PolycyclicRecognition.Finiteness.PolycyclicDualityComparison,
    `GroupTheory.PolycyclicRecognition.Finiteness.ProjectiveResolutionSyzygies,
    `GroupTheory.PolycyclicRecognition.Finiteness.RepCochainMaps,
    `GroupTheory.PolycyclicRecognition.Finiteness.SubgroupResolution,
    `GroupTheory.PolycyclicRecognition.Finiteness.TrivialGroupDuality,
    `GroupTheory.PolycyclicRecognition.Geometry.CanonicalHeight,
    `GroupTheory.PolycyclicRecognition.Geometry.CompactLieLaws,
    `GroupTheory.PolycyclicRecognition.Geometry.ComplexAdjointWeights,
    `GroupTheory.PolycyclicRecognition.Geometry.ComplexifiedCartan,
    `GroupTheory.PolycyclicRecognition.Geometry.ComplexifiedLieAutomorphism,
    `GroupTheory.PolycyclicRecognition.Geometry.ConstructExponential,
    `GroupTheory.PolycyclicRecognition.Geometry.CoordinateLieBrackets,
    `GroupTheory.PolycyclicRecognition.Geometry.DynkinLocalExponential,
    `GroupTheory.PolycyclicRecognition.Geometry.ExponentialIntegralCurve,
    `GroupTheory.PolycyclicRecognition.Geometry.ExponentialNaturality,
    `GroupTheory.PolycyclicRecognition.Geometry.ExponentialProduct,
    `GroupTheory.PolycyclicRecognition.Geometry.ExponentialProductChart,
    `GroupTheory.PolycyclicRecognition.Geometry.ExponentialTangentUniqueness,
    `GroupTheory.PolycyclicRecognition.Geometry.FiniteLieNorm,
    `GroupTheory.PolycyclicRecognition.Geometry.FiniteLieSmooth,
    `GroupTheory.PolycyclicRecognition.Geometry.GeneralizedLieEigenvectors,
    `GroupTheory.PolycyclicRecognition.Geometry.InvertibleJordanDecomposition,
    `GroupTheory.PolycyclicRecognition.Geometry.JordanLieFactor,
    `GroupTheory.PolycyclicRecognition.Geometry.LieConjugationDifferential,
    `GroupTheory.PolycyclicRecognition.Geometry.LieExponential,
    `GroupTheory.PolycyclicRecognition.Geometry.LieHomDifferential,
    `GroupTheory.PolycyclicRecognition.Geometry.LieProductDifferential,
    `GroupTheory.PolycyclicRecognition.Geometry.LocalExponentialOpen,
    `GroupTheory.PolycyclicRecognition.Geometry.LocalParameterSmoothness,
    `GroupTheory.PolycyclicRecognition.Geometry.ManifoldLocalCoordinates,
    `GroupTheory.PolycyclicRecognition.Geometry.ParametricLieWords,
    `GroupTheory.PolycyclicRecognition.Geometry.RealJordanLieFactor,
    `GroupTheory.PolycyclicRecognition.Geometry.RealLieJordanDecomposition,
    `GroupTheory.PolycyclicRecognition.Geometry.SemisimpleExponential,
    `GroupTheory.PolycyclicRecognition.Geometry.SemisimpleLieLogarithm,
    `GroupTheory.PolycyclicRecognition.Geometry.SimultaneousAdjointBasis,
    `GroupTheory.PolycyclicRecognition.Geometry.SmoothAutonomousCurve,
    `GroupTheory.PolycyclicRecognition.Geometry.SmoothExponentialCurve,
    `GroupTheory.PolycyclicRecognition.Geometry.SmoothIntegralCurve,
    `GroupTheory.PolycyclicRecognition.Geometry.SpectralLieDerivation,
    `GroupTheory.PolycyclicRecognition.Geometry.SpectralLogExponential,
    `GroupTheory.PolycyclicRecognition.Geometry.SplitLieQuotient,
    `GroupTheory.PolycyclicRecognition.Geometry.TriangularHeight,
    `GroupTheory.PolycyclicRecognition.Geometry.WeightedColumnBasis,
    `GroupTheory.Thompson.InvariantMean,
    `GroupTheory.Thompson.Model,
    `Imported.CoordinateWiseAdditivity.Gs003CoordinateL1,
    `Imported.CoordinateWiseAdditivity.PrimitiveDifference,
    `Probability.CriticalPercolation.Nilpotent.CentralCommutatorGeneration,
    `Probability.CriticalPercolation.Nilpotent.CentralCommutatorQuotient,
    `Probability.CriticalPercolation.Nilpotent.FGExtensions,
    `Probability.CriticalPercolation.Nilpotent.LowerCentralFG,
    `Probability.CriticalPercolation.Nilpotent.NilpotentSubgroupFG,
    `ProjectionObstruction.AlephMathlibBridge,
    `ProjectionObstruction.Factorization.LocalDifferentiableRetraction,
    `ProjectionObstruction.GaugeRigidity.DirectedCoordinateAdditivity,
    `ProjectionObstruction.GaugeRigidity.PowerGauge,
    `ProjectionObstruction.GaugeRigidity.RealCoordinateAdditivity,
  ]

@[default_target]
lean_lib AlephMathlibBridge where
  srcDir := ".."
  roots := projectionSources
  globs := projectionSources.map Lake.Glob.one

lean_lib GaugeClassificationMathlib where
  srcDir := ".."
  roots := #[
    `ProjectionObstruction.GaugeClassificationMathlib,
    `ProjectionObstruction.GaugeCycleBridge
  ]

lean_lib AlephInitSources where
  srcDir := "../.."
  roots := #[`Aleph]
  globs := #[
    .one `Aleph.«0.4.1.6.0.SignedCoordinateGauge»,
    .one `Aleph.«0.4.1.8.0.AlternatingRing»,
    .one `Aleph.«0.4.1.12.2.CycleQuotient»,
    .one `Aleph.«0.4.2.4.0.LipschitzDefect»,
    .one `Aleph.«0.4.2.7.0.SpectralSchatten»,
    .one `Aleph.«0.4.2.9.0.JordanQuaternion»
  ]

lean_lib ProjectionPaperDepositSources where
  srcDir := "../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4"
  roots := #[
    `ProjectionBounds,
    `po000_l001_projection_transfer,
    `po000_l001_replica_hierarchy,
    `po000_l002_affine_obstruction
  ]

lean_lib ProjectionPaperCore where
  srcDir := ".."
  roots := #[`ProjectionObstruction.PaperCore]
