import combinatorics.balanced_ryser.candidates.CandidateAbundance
import combinatorics.balanced_ryser.candidates.CandidateAbundanceAssembly
import combinatorics.balanced_ryser.candidates.CandidateAsymptotics
import combinatorics.balanced_ryser.candidates.CandidateBasics
import combinatorics.balanced_ryser.candidates.CandidateConditionalMean
import combinatorics.balanced_ryser.candidates.CandidateConstituentMoments
import combinatorics.balanced_ryser.candidates.CandidateCountAssembly
import combinatorics.balanced_ryser.candidates.CandidateDistinctLaw
import combinatorics.balanced_ryser.candidates.CandidateExternalTransport
import combinatorics.balanced_ryser.candidates.CandidateGeneratorPairFamily
import combinatorics.balanced_ryser.candidates.CandidateGeneratorPairModel
import combinatorics.balanced_ryser.candidates.CandidateGeneratorPairMoments
import combinatorics.balanced_ryser.candidates.CandidateGeneratorPairTail
import combinatorics.balanced_ryser.candidates.CandidateGeometricUniform
import combinatorics.balanced_ryser.candidates.CandidateGlobalLineMean
import combinatorics.balanced_ryser.candidates.CandidateGlobalLineModel
import combinatorics.balanced_ryser.candidates.CandidateGlobalLineTail
import combinatorics.balanced_ryser.candidates.CandidateGraphEndpoint
import combinatorics.balanced_ryser.candidates.CandidateGraphProbabilityReduction
import combinatorics.balanced_ryser.candidates.CandidateGraphReduction
import combinatorics.balanced_ryser.candidates.CandidateHighMoments
import combinatorics.balanced_ryser.candidates.CandidateLabelBridge
import combinatorics.balanced_ryser.candidates.CandidateLineHitFamily
import combinatorics.balanced_ryser.candidates.CandidateMixedExternal
import combinatorics.balanced_ryser.candidates.CandidateOldExternalOverlap
import combinatorics.balanced_ryser.candidates.CandidateOppositeTransport
import combinatorics.balanced_ryser.candidates.CandidatePairCounts
import combinatorics.balanced_ryser.candidates.CandidatePairFibers
import combinatorics.balanced_ryser.candidates.CandidatePairMoments
import combinatorics.balanced_ryser.candidates.CandidatePointFamily
import combinatorics.balanced_ryser.candidates.CandidatePrescriptionTransport
import combinatorics.balanced_ryser.candidates.CandidateProbabilityAssembly
import combinatorics.balanced_ryser.candidates.CandidateRetentionBridge
import combinatorics.balanced_ryser.candidates.CandidateRootCount
import combinatorics.balanced_ryser.candidates.CandidateRootFibers
import combinatorics.balanced_ryser.candidates.CandidateSuccessfulAssembly
import combinatorics.balanced_ryser.candidates.CandidateTwoLineFamily
import combinatorics.balanced_ryser.candidates.CandidateTwoLineMoments
import combinatorics.balanced_ryser.candidates.CandidateUniform
import combinatorics.balanced_ryser.candidates.CandidateValidityAssembly
import combinatorics.balanced_ryser.candidates.CandidateWitnessProbability
import combinatorics.balanced_ryser.candidates.ExposedExternalSum
import combinatorics.balanced_ryser.candidates.ExposedOppositeSum
import combinatorics.balanced_ryser.candidates.ExternalFreshGeneratorBound
import combinatorics.balanced_ryser.candidates.ExternalWitnessModel
import combinatorics.balanced_ryser.candidates.ExternalWitnessMoments
import combinatorics.balanced_ryser.candidates.ExternalWitnessOldBridge
import combinatorics.balanced_ryser.candidates.ExternalWitnessTail
import combinatorics.balanced_ryser.candidates.FreshExternalCountBound
import combinatorics.balanced_ryser.candidates.FreshExternalCounting
import combinatorics.balanced_ryser.candidates.MixedExternalAssembly
import combinatorics.balanced_ryser.candidates.OppositeAssembly
import combinatorics.balanced_ryser.candidates.OppositeTail
import combinatorics.balanced_ryser.construction.ConfigurationHypergraphSemantics
import combinatorics.balanced_ryser.construction.ConfigurationRealization
import combinatorics.balanced_ryser.construction.ConfigurationRealizationBridge
import combinatorics.balanced_ryser.construction.ConstructionStructure
import combinatorics.balanced_ryser.construction.CoverObstruction
import combinatorics.balanced_ryser.construction.DeterministicReduction
import combinatorics.balanced_ryser.construction.ExternalWitnessPartition
import combinatorics.balanced_ryser.construction.Hypergraph
import combinatorics.balanced_ryser.construction.HypergraphSemantics
import combinatorics.balanced_ryser.construction.LocalCoverObstruction
import combinatorics.balanced_ryser.construction.PartitionEncoding
import combinatorics.balanced_ryser.construction.PartitionHypergraph
import combinatorics.balanced_ryser.construction.ValidChoice
import combinatorics.balanced_ryser.deletion.ConfigurationDeletion
import combinatorics.balanced_ryser.deletion.DeletionAssignments
import combinatorics.balanced_ryser.deletion.DeletionConditionalAssembly
import combinatorics.balanced_ryser.deletion.DeletionCountingExposure
import combinatorics.balanced_ryser.deletion.DeletionLawNormalization
import combinatorics.balanced_ryser.deletion.GeometricDeletionCounting
import combinatorics.balanced_ryser.deletion.SelectedDeletionEventsLemmas
import combinatorics.balanced_ryser.deletion.SelectedDeletionFromSelection
import combinatorics.balanced_ryser.deletion.UniformDeletionEnumeration
import combinatorics.balanced_ryser.deletion.UniformDeletionMoments
import combinatorics.balanced_ryser.incidence.AffineDoubleCount
import combinatorics.balanced_ryser.incidence.AffineIncidence
import combinatorics.balanced_ryser.incidence.AffineInjectionExposure
import combinatorics.balanced_ryser.incidence.AffineInjectionGuards
import combinatorics.balanced_ryser.incidence.AffineMomentAlgebraLemmas
import combinatorics.balanced_ryser.incidence.AffinePermutationExposure
import combinatorics.balanced_ryser.incidence.AffinePlaneOrderExposure
import combinatorics.balanced_ryser.incidence.AffineProfileParameter
import combinatorics.balanced_ryser.incidence.AffineSecondMoment
import combinatorics.balanced_ryser.incidence.AlignedFreshIncidence
import combinatorics.balanced_ryser.incidence.AlignedGeneratorIncidence
import combinatorics.balanced_ryser.incidence.AlignedGlobalProjectedIncidence
import combinatorics.balanced_ryser.incidence.CandidateConditionalFreshIncidence
import combinatorics.balanced_ryser.incidence.CandidateIncidenceCompletion
import combinatorics.balanced_ryser.incidence.CandidateIncidenceCountTransport
import combinatorics.balanced_ryser.incidence.CandidateIncidenceInitialSums
import combinatorics.balanced_ryser.incidence.CandidateIncidenceModel
import combinatorics.balanced_ryser.incidence.CandidateIncidenceRootSums
import combinatorics.balanced_ryser.incidence.CandidateIncidenceTransport
import combinatorics.balanced_ryser.incidence.CandidatePartialPointIncidence
import combinatorics.balanced_ryser.incidence.CandidatePointIncidence
import combinatorics.balanced_ryser.incidence.CandidatePointIncidenceMean
import combinatorics.balanced_ryser.incidence.CandidateSmallIncidence
import combinatorics.balanced_ryser.incidence.CorePencilAssembly
import combinatorics.balanced_ryser.incidence.CorePencilFieldTransport
import combinatorics.balanced_ryser.incidence.CorePencilReduction
import combinatorics.balanced_ryser.incidence.LocalLargePencils
import combinatorics.balanced_ryser.incidence.PartialIncidence
import combinatorics.balanced_ryser.incidence.PartialIncidenceCounts
import combinatorics.balanced_ryser.incidence.PencilOccupancy
import combinatorics.balanced_ryser.incidence.PencilReuseEndpoint
import combinatorics.balanced_ryser.incidence.PrimeStabilityEndpoint
import combinatorics.balanced_ryser.incidence.PrimeStabilityReduction
import combinatorics.balanced_ryser.incidence.Projective2
import combinatorics.balanced_ryser.incidence.ProjectiveModel
import combinatorics.balanced_ryser.incidence.ProjectiveNormalization
import combinatorics.balanced_ryser.incidence.ProjectiveSkewCounting
import combinatorics.balanced_ryser.incidence.RepeatedIncidences
import combinatorics.balanced_ryser.incidence.SmallProjectiveArithmetic
import combinatorics.balanced_ryser.incidence.SmallProjectiveStability
import combinatorics.balanced_ryser.incidence.SmallProjectiveStabilityReduction
import combinatorics.balanced_ryser.incidence.StabilityAlgebraAssembly
import combinatorics.balanced_ryser.incidence.StabilityBlocking
import combinatorics.balanced_ryser.incidence.StabilityCoprimeReduction
import combinatorics.balanced_ryser.incidence.StabilityDegreeBudget
import combinatorics.balanced_ryser.incidence.StabilityFinalRefinement
import combinatorics.balanced_ryser.incidence.StabilityGridDegree
import combinatorics.balanced_ryser.incidence.StabilityLargeFiber
import combinatorics.balanced_ryser.incidence.StabilityPolynomial
import combinatorics.balanced_ryser.incidence.StabilityRootDivisibility
import combinatorics.balanced_ryser.incidence.StabilitySkewCountLemmas
import combinatorics.balanced_ryser.incidence.StabilityTangents
import combinatorics.balanced_ryser.incidence.UnusedOffsetIncidence
import combinatorics.balanced_ryser.local.AlignedFreshCoordinate
import combinatorics.balanced_ryser.local.AlignedFreshHistory
import combinatorics.balanced_ryser.local.AlignedGlobalCardinality
import combinatorics.balanced_ryser.local.AlignedGlobalCurrentTuple
import combinatorics.balanced_ryser.local.AlignedGlobalEarlyUsedTest
import combinatorics.balanced_ryser.local.AlignedGlobalGeneratorTest
import combinatorics.balanced_ryser.local.AlignedGlobalHistory
import combinatorics.balanced_ryser.local.AlignedGlobalProduct
import combinatorics.balanced_ryser.local.AlignedHistoryKernel
import combinatorics.balanced_ryser.local.AlignedPointLaw
import combinatorics.balanced_ryser.local.AlignedProjectedCollinearTest
import combinatorics.balanced_ryser.local.AlignedProjectedExposure
import combinatorics.balanced_ryser.local.AlignedProjectedMean
import combinatorics.balanced_ryser.local.AlignedStateTransition
import combinatorics.balanced_ryser.local.AlignedTokenPointLaw
import combinatorics.balanced_ryser.local.AlignedUnusedLaw
import combinatorics.balanced_ryser.local.AlignedUnusedTripleBound
import combinatorics.balanced_ryser.local.AlignedUsedTestTransport
import combinatorics.balanced_ryser.local.AlignmentNoBias
import combinatorics.balanced_ryser.local.AlignmentNormalization
import combinatorics.balanced_ryser.local.AlignmentStepLaw
import combinatorics.balanced_ryser.local.ConfigurationReuse
import combinatorics.balanced_ryser.local.FinalLocalEndpoint
import combinatorics.balanced_ryser.local.GlobalAlignedParentCoordinates
import combinatorics.balanced_ryser.local.InjectionConditioning
import combinatorics.balanced_ryser.local.LocalAcyclicSpecifications
import combinatorics.balanced_ryser.local.LocalAsymptotics
import combinatorics.balanced_ryser.local.LocalBadCoverSpecifications
import combinatorics.balanced_ryser.local.LocalConditionFibers
import combinatorics.balanced_ryser.local.LocalConditionSpec
import combinatorics.balanced_ryser.local.LocalConditionUnusedSupport
import combinatorics.balanced_ryser.local.LocalCoverMarking
import combinatorics.balanced_ryser.local.LocalDirectionAssignments
import combinatorics.balanced_ryser.local.LocalEndpointCompletion
import combinatorics.balanced_ryser.local.LocalEndpointReduction
import combinatorics.balanced_ryser.local.LocalExposureTiming
import combinatorics.balanced_ryser.local.LocalFailureReduction
import combinatorics.balanced_ryser.local.LocalFourEventProbability
import combinatorics.balanced_ryser.local.LocalFourEventUnion
import combinatorics.balanced_ryser.local.LocalFourEventWitnesses
import combinatorics.balanced_ryser.local.LocalFourEvents
import combinatorics.balanced_ryser.local.LocalHighReuseEndpoint
import combinatorics.balanced_ryser.local.LocalInjectionBudget
import combinatorics.balanced_ryser.local.LocalInjectionFreeLaw
import combinatorics.balanced_ryser.local.LocalInjectionLaw
import combinatorics.balanced_ryser.local.LocalNoninjectiveContribution
import combinatorics.balanced_ryser.local.LocalPatternEvents
import combinatorics.balanced_ryser.local.LocalPrecoverageTransport
import combinatorics.balanced_ryser.local.LocalPrescribedGeometry
import combinatorics.balanced_ryser.local.LocalQuantitativeAssembly
import combinatorics.balanced_ryser.local.LocalSelectedKernel
import combinatorics.balanced_ryser.local.LocalSmallReuseAssembly
import combinatorics.balanced_ryser.local.LocalSpecificationEncoding
import combinatorics.balanced_ryser.local.LocalSpecificationProbability
import combinatorics.balanced_ryser.local.LocalSpecificationTransport
import combinatorics.balanced_ryser.local.LocalTiming
import combinatorics.balanced_ryser.local.LocalTwoReuseEndpoint
import combinatorics.balanced_ryser.local.LocalTwoReuseMean
import combinatorics.balanced_ryser.local.LocalTwoReuseUsedEvents
import combinatorics.balanced_ryser.local.LocalUnusedEventBridge
import combinatorics.balanced_ryser.local.LocalUnusedOffsetProbability
import combinatorics.balanced_ryser.local.LocalUnusedTripleProbability
import combinatorics.balanced_ryser.local.LocalUsedEventMean
import combinatorics.balanced_ryser.local.LocalUsedEventTiming
import combinatorics.balanced_ryser.local.LocalUsedEventUnion
import combinatorics.balanced_ryser.local.LocalUsedFreshMean
import combinatorics.balanced_ryser.local.OneReuseDecomposition
import combinatorics.balanced_ryser.local.PartialAlignment
import combinatorics.balanced_ryser.local.ReuseGlobalExtension
import combinatorics.balanced_ryser.local.ReuseScheduleBounds
import combinatorics.balanced_ryser.local.ReuseSourceWitness
import combinatorics.balanced_ryser.probability.Assembly
import combinatorics.balanced_ryser.probability.AtypicalLines
import combinatorics.balanced_ryser.probability.BoundedDrift
import combinatorics.balanced_ryser.probability.ConditionalMGFStep
import combinatorics.balanced_ryser.probability.ConditionalMultiplicity
import combinatorics.balanced_ryser.probability.ConditionalOrderLaw
import combinatorics.balanced_ryser.probability.CoreRepresentativeEquivalence
import combinatorics.balanced_ryser.probability.CountingExposureKernel
import combinatorics.balanced_ryser.probability.CountingJointLaw
import combinatorics.balanced_ryser.probability.CoverCountingExposure
import combinatorics.balanced_ryser.probability.CylinderUnionBound
import combinatorics.balanced_ryser.probability.DriftUnionBound
import combinatorics.balanced_ryser.probability.EqualityPatternOrdering
import combinatorics.balanced_ryser.probability.ExactMultiplicity
import combinatorics.balanced_ryser.probability.ExposureInterleaving
import combinatorics.balanced_ryser.probability.ExposureMeshLimits
import combinatorics.balanced_ryser.probability.ExposurePrefixCard
import combinatorics.balanced_ryser.probability.ExposureSchedule
import combinatorics.balanced_ryser.probability.ExposureScheduleOrder
import combinatorics.balanced_ryser.probability.FiniteCenteredPatternLemmas
import combinatorics.balanced_ryser.probability.FiniteConditionalAveraging
import combinatorics.balanced_ryser.probability.FiniteDependencyRank
import combinatorics.balanced_ryser.probability.FiniteFixedLaw
import combinatorics.balanced_ryser.probability.FiniteKernelPotential
import combinatorics.balanced_ryser.probability.ForwardDependencyExtraction
import combinatorics.balanced_ryser.probability.FourCycle
import combinatorics.balanced_ryser.probability.FreshDoublePrescription
import combinatorics.balanced_ryser.probability.FreshRandomWitness
import combinatorics.balanced_ryser.probability.FreshTupleConstraints
import combinatorics.balanced_ryser.probability.FreshWitnessConditional
import combinatorics.balanced_ryser.probability.FreshWitnessCounting
import combinatorics.balanced_ryser.probability.FullyExposedTargets
import combinatorics.balanced_ryser.probability.GlobalRootConditioning
import combinatorics.balanced_ryser.probability.IndependentTrials2
import combinatorics.balanced_ryser.probability.IndependentTrials3
import combinatorics.balanced_ryser.probability.LogTail
import combinatorics.balanced_ryser.probability.MainAssembly
import combinatorics.balanced_ryser.probability.NearCoverLimit
import combinatorics.balanced_ryser.probability.PMFConditioningMap
import combinatorics.balanced_ryser.probability.PatternAllowedEventTails
import combinatorics.balanced_ryser.probability.PatternAllowedGate
import combinatorics.balanced_ryser.probability.PatternAllowedSourceTails
import combinatorics.balanced_ryser.probability.PatternConditionalMean
import combinatorics.balanced_ryser.probability.PatternExposureBoundary
import combinatorics.balanced_ryser.probability.PatternExposureIdentities
import combinatorics.balanced_ryser.probability.PatternGate
import combinatorics.balanced_ryser.probability.PatternLabelRestriction
import combinatorics.balanced_ryser.probability.PatternMoments
import combinatorics.balanced_ryser.probability.PatternMomentsLemmas
import combinatorics.balanced_ryser.probability.PatternSourceTails
import combinatorics.balanced_ryser.probability.PatternTailAsymptotics
import combinatorics.balanced_ryser.probability.PermutationExposureMean
import combinatorics.balanced_ryser.probability.PointEdgeInjective
import combinatorics.balanced_ryser.probability.RobustNearCover
import combinatorics.balanced_ryser.probability.RootChildCount
import combinatorics.balanced_ryser.probability.RootChildDependence
import combinatorics.balanced_ryser.probability.RootSuccessAsymptotics
import combinatorics.balanced_ryser.probability.ScheduledCountingExposure
import combinatorics.balanced_ryser.probability.ScheduledCountingLaw
import combinatorics.balanced_ryser.probability.ScheduledMarksBridge
import combinatorics.balanced_ryser.probability.SectionAssembly
import combinatorics.balanced_ryser.probability.SelectedExperimentLaw
import combinatorics.balanced_ryser.probability.SelectedSuccessMass
import combinatorics.balanced_ryser.probability.SizeThreshold
import combinatorics.balanced_ryser.probability.SlotEdges2
import combinatorics.balanced_ryser.probability.StoppedIncrements
import combinatorics.balanced_ryser.probability.SurplusAcyclic
import combinatorics.balanced_ryser.probability.TailConditioning2
import combinatorics.balanced_ryser.probability.TailProductBounds
import combinatorics.balanced_ryser.probability.UncoveredExchange
import combinatorics.balanced_ryser.probability.UnexposedTupleLaw
import combinatorics.balanced_ryser.probability.UniformKernel
import combinatorics.balanced_ryser.probability.UnusedOffsetAveraging
import combinatorics.balanced_ryser.probability.WitnessCounting
import combinatorics.balanced_ryser.profiles.ConditionalOrderDetection
import combinatorics.balanced_ryser.profiles.MarkedExposureNumerics
import combinatorics.balanced_ryser.profiles.ProfileClassLimits
import combinatorics.balanced_ryser.profiles.ProfileClassMargin
import combinatorics.balanced_ryser.profiles.ProfileCompactness
import combinatorics.balanced_ryser.profiles.ProfileCountingAssembly
import combinatorics.balanced_ryser.profiles.ProfileCountingEndpoint
import combinatorics.balanced_ryser.profiles.ProfileDetectionConcentration
import combinatorics.balanced_ryser.profiles.ProfileDetectionNull
import combinatorics.balanced_ryser.profiles.ProfileDetectionSource
import combinatorics.balanced_ryser.profiles.ProfileFiniteMarks
import combinatorics.balanced_ryser.profiles.ProfileFiniteScheduledLemmas
import combinatorics.balanced_ryser.profiles.ProfileGridDetection
import combinatorics.balanced_ryser.profiles.ProfileGridProducts
import combinatorics.balanced_ryser.profiles.ProfileLimitLaws
import combinatorics.balanced_ryser.profiles.ProfileMarginalContinuity
import combinatorics.balanced_ryser.profiles.ProfileMarginalLimitTV
import combinatorics.balanced_ryser.profiles.ProfileMarginalLimits
import combinatorics.balanced_ryser.profiles.ProfileMarkedError
import combinatorics.balanced_ryser.profiles.ProfileMarkedOrders
import combinatorics.balanced_ryser.profiles.ProfileMarksLimit
import combinatorics.balanced_ryser.profiles.ProfileOrderComplements
import combinatorics.balanced_ryser.profiles.ProfilePoissonLemmas
import combinatorics.balanced_ryser.profiles.ProfileScheduledApproximation
import combinatorics.balanced_ryser.profiles.ProfileScheduledMargin
import combinatorics.balanced_ryser.profiles.ProfileScheduledMarks
import combinatorics.balanced_ryser.profiles.ProfileSourceMarkLiminf
import combinatorics.balanced_ryser.profiles.ProfileSourceMarkLimit
import combinatorics.balanced_ryser.profiles.ProfileTargetExclusion
import combinatorics.balanced_ryser.profiles.ProfileWitnessPayment
import combinatorics.balanced_ryser.profiles.RobustFromProfileCounting
import combinatorics.balanced_ryser.profiles.UniformDetectionMargin
import combinatorics.balanced_ryser.profiles.WitnessDetection
import combinatorics.balanced_ryser.selection.CensoredDrift
import combinatorics.balanced_ryser.selection.DistinctInitialOccupancy
import combinatorics.balanced_ryser.selection.InitialOccupancyUniform
import combinatorics.balanced_ryser.selection.OccupancyClassVisibility
import combinatorics.balanced_ryser.selection.ProfileOccupancy2
import combinatorics.balanced_ryser.selection.RobustOccupancyAssembly
import combinatorics.balanced_ryser.selection.SelectionAuxiliaryConcentration
import combinatorics.balanced_ryser.selection.SelectionCensorMassBounds
import combinatorics.balanced_ryser.selection.SelectionCensorProbability
import combinatorics.balanced_ryser.selection.SelectionCensoredJumps
import combinatorics.balanced_ryser.selection.SelectionCensoring
import combinatorics.balanced_ryser.selection.SelectionConcentrationAsymptotics
import combinatorics.balanced_ryser.selection.SelectionConcentrationUniform
import combinatorics.balanced_ryser.selection.SelectionConditionedLaw
import combinatorics.balanced_ryser.selection.SelectionDraw
import combinatorics.balanced_ryser.selection.SelectionEndpoint
import combinatorics.balanced_ryser.selection.SelectionFirstAbortFinal
import combinatorics.balanced_ryser.selection.SelectionLineCylinder
import combinatorics.balanced_ryser.selection.SelectionOccupancyAgreement
import combinatorics.balanced_ryser.selection.SelectionOccupancyUniform
import combinatorics.balanced_ryser.selection.SelectionPostabort
import combinatorics.balanced_ryser.selection.SelectionProcessOccupancy
import combinatorics.balanced_ryser.selection.SelectionProcessThinning
import combinatorics.balanced_ryser.selection.SelectionSourceConcentration
import combinatorics.balanced_ryser.selection.SelectionState
import combinatorics.balanced_ryser.selection.SelectionSuccessBound
import combinatorics.balanced_ryser.selection.SelectionSuccessUniform
import combinatorics.balanced_ryser.selection.SelectionTailCheck
import combinatorics.balanced_ryser.selection.SelectionTailPotential
import combinatorics.balanced_ryser.selection.SelectionUniformAssembly

namespace OAI

universe u v w

open scoped BigOperators

namespace Balanced
open scoped _root_.Balanced

theorem prime_stability : PrimeStability.{u} := primeStability_proof

theorem selection : SelectionStatement.{u,v,w} := selection_proof

theorem candidate_graph : CandidateGraphResult.{u} := candidateGraph_proof

theorem deletion_domination : SelectedDeletionResult.{u} :=
  SelectedDeletion.result_of_candidate_and_selection candidateGraph_proof selection_proof

theorem pencil_reuse : Local.PencilReuseResult.{u} := pencilReuse_proof

theorem pencil_small_reuse : Local.PencilSmallReuseResult.{u} :=
  Local.pencilSmallReuse_proof

theorem pencil_two_reuses : Local.PencilTwoReusesResult.{u} :=
  Local.pencilTwoReuses_proof

theorem pattern_moments : PatternMomentsResult.{u} := patternMoments_proof

theorem deterministic_reduction : DeterministicReduction.{u} :=
  deterministicReduction_proof

theorem independent_trial_jumps : IndependentTrialJumps.{u,v} :=
  independentTrialJumps_proof

theorem bounded_drift_concentration : BoundedDriftConcentration.{u} :=
  boundedDriftConcentration_proof

theorem affine_second_moment (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    AffineSecondMoment F := affineSecondMoment_proof

theorem tail_conditioning {I : Type u} {Q : I → Type v}
    [Fintype I] [∀ i, Fintype (Q i)]
    [∀ i, MeasurableSpace (Q i)] [∀ i, MeasurableSingletonClass (Q i)]
    (G : SimpleGraph (Sigma Q)) [DecidableRel G.Adj]
    (hno : TailGraph.NoWithinSlotEdges G Sigma.fst)
    (hmin : 3 ≤ TailConditioning.minSlotSize Q)
    (hsparse : (G.maxDegree : ℝ) / TailConditioning.minSlotSize Q ≤ 1 / 8) :
    0 < (Slots.law Q).real (TailConditioning.independentTransversals Q G) ∧
      ∀ (J : Finset I) (a : Slots.Assignment Q),
        TailConditioning.conditionalCylinder Q G J a ≤
          Real.exp ((J.card : ℝ) / 2) * ∏ i ∈ J, (Fintype.card (Q i) : ℝ)⁻¹ :=
  TailConditioning.tail_conditioning G hno hmin hsparse

theorem profile_counting : ProfileCountingResult.{u} := profileCounting_proof

theorem robust_deletion : RobustDeletionResult.{u} :=
  robustDeletion_of_profileCounting profile_counting

theorem core_pencil : CorePencilResult.{u} :=
  corePencilResult_of_robustDeletion_primeStability robust_deletion prime_stability

theorem pencil_local : Local.PencilLocalResult.{u} := Local.pencilLocal_proof

theorem main_result : MainResult :=
  mainResult_of_selectedDeletion_corePencil_local_deterministic
    deterministic_reduction deletion_domination core_pencil pencil_local

end Balanced

end OAI
