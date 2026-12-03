import Combinatorics.BalancedRyser.Candidates.CandidateAbundance
import Combinatorics.BalancedRyser.Candidates.CandidateAbundanceAssembly
import Combinatorics.BalancedRyser.Candidates.CandidateAsymptotics
import Combinatorics.BalancedRyser.Candidates.CandidateBasics
import Combinatorics.BalancedRyser.Candidates.CandidateConditionalMean
import Combinatorics.BalancedRyser.Candidates.CandidateConstituentMoments
import Combinatorics.BalancedRyser.Candidates.CandidateCountAssembly
import Combinatorics.BalancedRyser.Candidates.CandidateDistinctLaw
import Combinatorics.BalancedRyser.Candidates.CandidateExternalTransport
import Combinatorics.BalancedRyser.Candidates.CandidateGeneratorPairFamily
import Combinatorics.BalancedRyser.Candidates.CandidateGeneratorPairModel
import Combinatorics.BalancedRyser.Candidates.CandidateGeneratorPairMoments
import Combinatorics.BalancedRyser.Candidates.CandidateGeneratorPairTail
import Combinatorics.BalancedRyser.Candidates.CandidateGeometricUniform
import Combinatorics.BalancedRyser.Candidates.CandidateGlobalLineMean
import Combinatorics.BalancedRyser.Candidates.CandidateGlobalLineModel
import Combinatorics.BalancedRyser.Candidates.CandidateGlobalLineTail
import Combinatorics.BalancedRyser.Candidates.CandidateGraphEndpoint
import Combinatorics.BalancedRyser.Candidates.CandidateGraphProbabilityReduction
import Combinatorics.BalancedRyser.Candidates.CandidateGraphReduction
import Combinatorics.BalancedRyser.Candidates.CandidateHighMoments
import Combinatorics.BalancedRyser.Candidates.CandidateLabelBridge
import Combinatorics.BalancedRyser.Candidates.CandidateLineHitFamily
import Combinatorics.BalancedRyser.Candidates.CandidateMixedExternal
import Combinatorics.BalancedRyser.Candidates.CandidateOldExternalOverlap
import Combinatorics.BalancedRyser.Candidates.CandidateOppositeTransport
import Combinatorics.BalancedRyser.Candidates.CandidatePairCounts
import Combinatorics.BalancedRyser.Candidates.CandidatePairFibers
import Combinatorics.BalancedRyser.Candidates.CandidatePairMoments
import Combinatorics.BalancedRyser.Candidates.CandidatePointFamily
import Combinatorics.BalancedRyser.Candidates.CandidatePrescriptionTransport
import Combinatorics.BalancedRyser.Candidates.CandidateProbabilityAssembly
import Combinatorics.BalancedRyser.Candidates.CandidateRetentionBridge
import Combinatorics.BalancedRyser.Candidates.CandidateRootCount
import Combinatorics.BalancedRyser.Candidates.CandidateRootFibers
import Combinatorics.BalancedRyser.Candidates.CandidateSuccessfulAssembly
import Combinatorics.BalancedRyser.Candidates.CandidateTwoLineFamily
import Combinatorics.BalancedRyser.Candidates.CandidateTwoLineMoments
import Combinatorics.BalancedRyser.Candidates.CandidateUniform
import Combinatorics.BalancedRyser.Candidates.CandidateValidityAssembly
import Combinatorics.BalancedRyser.Candidates.CandidateWitnessProbability
import Combinatorics.BalancedRyser.Candidates.ExposedExternalSum
import Combinatorics.BalancedRyser.Candidates.ExposedOppositeSum
import Combinatorics.BalancedRyser.Candidates.ExternalFreshGeneratorBound
import Combinatorics.BalancedRyser.Candidates.ExternalWitnessModel
import Combinatorics.BalancedRyser.Candidates.ExternalWitnessMoments
import Combinatorics.BalancedRyser.Candidates.ExternalWitnessOldBridge
import Combinatorics.BalancedRyser.Candidates.ExternalWitnessTail
import Combinatorics.BalancedRyser.Candidates.FreshExternalCountBound
import Combinatorics.BalancedRyser.Candidates.FreshExternalCounting
import Combinatorics.BalancedRyser.Candidates.MixedExternalAssembly
import Combinatorics.BalancedRyser.Candidates.OppositeAssembly
import Combinatorics.BalancedRyser.Candidates.OppositeTail
import Combinatorics.BalancedRyser.Construction.ConfigurationHypergraphSemantics
import Combinatorics.BalancedRyser.Construction.ConfigurationRealization
import Combinatorics.BalancedRyser.Construction.ConfigurationRealizationBridge
import Combinatorics.BalancedRyser.Construction.ConstructionStructure
import Combinatorics.BalancedRyser.Construction.CoverObstruction
import Combinatorics.BalancedRyser.Construction.DeterministicReduction
import Combinatorics.BalancedRyser.Construction.ExternalWitnessPartition
import Combinatorics.BalancedRyser.Construction.Hypergraph
import Combinatorics.BalancedRyser.Construction.HypergraphSemantics
import Combinatorics.BalancedRyser.Construction.LocalCoverObstruction
import Combinatorics.BalancedRyser.Construction.PartitionEncoding
import Combinatorics.BalancedRyser.Construction.PartitionHypergraph
import Combinatorics.BalancedRyser.Construction.ValidChoice
import Combinatorics.BalancedRyser.Deletion.ConfigurationDeletion
import Combinatorics.BalancedRyser.Deletion.DeletionAssignments
import Combinatorics.BalancedRyser.Deletion.DeletionConditionalAssembly
import Combinatorics.BalancedRyser.Deletion.DeletionCountingExposure
import Combinatorics.BalancedRyser.Deletion.DeletionLawNormalization
import Combinatorics.BalancedRyser.Deletion.GeometricDeletionCounting
import Combinatorics.BalancedRyser.Deletion.SelectedDeletionEventsLemmas
import Combinatorics.BalancedRyser.Deletion.SelectedDeletionFromSelection
import Combinatorics.BalancedRyser.Deletion.UniformDeletionEnumeration
import Combinatorics.BalancedRyser.Deletion.UniformDeletionMoments
import Combinatorics.BalancedRyser.Incidence.AffineDoubleCount
import Combinatorics.BalancedRyser.Incidence.AffineIncidence
import Combinatorics.BalancedRyser.Incidence.AffineInjectionExposure
import Combinatorics.BalancedRyser.Incidence.AffineInjectionGuards
import Combinatorics.BalancedRyser.Incidence.AffineMomentAlgebraLemmas
import Combinatorics.BalancedRyser.Incidence.AffinePermutationExposure
import Combinatorics.BalancedRyser.Incidence.AffinePlaneOrderExposure
import Combinatorics.BalancedRyser.Incidence.AffineProfileParameter
import Combinatorics.BalancedRyser.Incidence.AffineSecondMoment
import Combinatorics.BalancedRyser.Incidence.AlignedFreshIncidence
import Combinatorics.BalancedRyser.Incidence.AlignedGeneratorIncidence
import Combinatorics.BalancedRyser.Incidence.AlignedGlobalProjectedIncidence
import Combinatorics.BalancedRyser.Incidence.CandidateConditionalFreshIncidence
import Combinatorics.BalancedRyser.Incidence.CandidateIncidenceCompletion
import Combinatorics.BalancedRyser.Incidence.CandidateIncidenceCountTransport
import Combinatorics.BalancedRyser.Incidence.CandidateIncidenceInitialSums
import Combinatorics.BalancedRyser.Incidence.CandidateIncidenceModel
import Combinatorics.BalancedRyser.Incidence.CandidateIncidenceRootSums
import Combinatorics.BalancedRyser.Incidence.CandidateIncidenceTransport
import Combinatorics.BalancedRyser.Incidence.CandidatePartialPointIncidence
import Combinatorics.BalancedRyser.Incidence.CandidatePointIncidence
import Combinatorics.BalancedRyser.Incidence.CandidatePointIncidenceMean
import Combinatorics.BalancedRyser.Incidence.CandidateSmallIncidence
import Combinatorics.BalancedRyser.Incidence.CorePencilAssembly
import Combinatorics.BalancedRyser.Incidence.CorePencilFieldTransport
import Combinatorics.BalancedRyser.Incidence.CorePencilReduction
import Combinatorics.BalancedRyser.Incidence.LocalLargePencils
import Combinatorics.BalancedRyser.Incidence.PartialIncidence
import Combinatorics.BalancedRyser.Incidence.PartialIncidenceCounts
import Combinatorics.BalancedRyser.Incidence.PencilOccupancy
import Combinatorics.BalancedRyser.Incidence.PencilReuseEndpoint
import Combinatorics.BalancedRyser.Incidence.PrimeStabilityEndpoint
import Combinatorics.BalancedRyser.Incidence.PrimeStabilityReduction
import Combinatorics.BalancedRyser.Incidence.Projective2
import Combinatorics.BalancedRyser.Incidence.ProjectiveModel
import Combinatorics.BalancedRyser.Incidence.ProjectiveNormalization
import Combinatorics.BalancedRyser.Incidence.ProjectiveSkewCounting
import Combinatorics.BalancedRyser.Incidence.RepeatedIncidences
import Combinatorics.BalancedRyser.Incidence.SmallProjectiveArithmetic
import Combinatorics.BalancedRyser.Incidence.SmallProjectiveStability
import Combinatorics.BalancedRyser.Incidence.SmallProjectiveStabilityReduction
import Combinatorics.BalancedRyser.Incidence.StabilityAlgebraAssembly
import Combinatorics.BalancedRyser.Incidence.StabilityBlocking
import Combinatorics.BalancedRyser.Incidence.StabilityCoprimeReduction
import Combinatorics.BalancedRyser.Incidence.StabilityDegreeBudget
import Combinatorics.BalancedRyser.Incidence.StabilityFinalRefinement
import Combinatorics.BalancedRyser.Incidence.StabilityGridDegree
import Combinatorics.BalancedRyser.Incidence.StabilityLargeFiber
import Combinatorics.BalancedRyser.Incidence.StabilityPolynomial
import Combinatorics.BalancedRyser.Incidence.StabilityRootDivisibility
import Combinatorics.BalancedRyser.Incidence.StabilitySkewCountLemmas
import Combinatorics.BalancedRyser.Incidence.StabilityTangents
import Combinatorics.BalancedRyser.Incidence.UnusedOffsetIncidence
import Combinatorics.BalancedRyser.Local.AlignedFreshCoordinate
import Combinatorics.BalancedRyser.Local.AlignedFreshHistory
import Combinatorics.BalancedRyser.Local.AlignedGlobalCardinality
import Combinatorics.BalancedRyser.Local.AlignedGlobalCurrentTuple
import Combinatorics.BalancedRyser.Local.AlignedGlobalEarlyUsedTest
import Combinatorics.BalancedRyser.Local.AlignedGlobalGeneratorTest
import Combinatorics.BalancedRyser.Local.AlignedGlobalHistory
import Combinatorics.BalancedRyser.Local.AlignedGlobalProduct
import Combinatorics.BalancedRyser.Local.AlignedHistoryKernel
import Combinatorics.BalancedRyser.Local.AlignedPointLaw
import Combinatorics.BalancedRyser.Local.AlignedProjectedCollinearTest
import Combinatorics.BalancedRyser.Local.AlignedProjectedExposure
import Combinatorics.BalancedRyser.Local.AlignedProjectedMean
import Combinatorics.BalancedRyser.Local.AlignedStateTransition
import Combinatorics.BalancedRyser.Local.AlignedTokenPointLaw
import Combinatorics.BalancedRyser.Local.AlignedUnusedLaw
import Combinatorics.BalancedRyser.Local.AlignedUnusedTripleBound
import Combinatorics.BalancedRyser.Local.AlignedUsedTestTransport
import Combinatorics.BalancedRyser.Local.AlignmentNoBias
import Combinatorics.BalancedRyser.Local.AlignmentNormalization
import Combinatorics.BalancedRyser.Local.AlignmentStepLaw
import Combinatorics.BalancedRyser.Local.ConfigurationReuse
import Combinatorics.BalancedRyser.Local.FinalLocalEndpoint
import Combinatorics.BalancedRyser.Local.GlobalAlignedParentCoordinates
import Combinatorics.BalancedRyser.Local.InjectionConditioning
import Combinatorics.BalancedRyser.Local.LocalAcyclicSpecifications
import Combinatorics.BalancedRyser.Local.LocalAsymptotics
import Combinatorics.BalancedRyser.Local.LocalBadCoverSpecifications
import Combinatorics.BalancedRyser.Local.LocalConditionFibers
import Combinatorics.BalancedRyser.Local.LocalConditionSpec
import Combinatorics.BalancedRyser.Local.LocalConditionUnusedSupport
import Combinatorics.BalancedRyser.Local.LocalCoverMarking
import Combinatorics.BalancedRyser.Local.LocalDirectionAssignments
import Combinatorics.BalancedRyser.Local.LocalEndpointCompletion
import Combinatorics.BalancedRyser.Local.LocalEndpointReduction
import Combinatorics.BalancedRyser.Local.LocalExposureTiming
import Combinatorics.BalancedRyser.Local.LocalFailureReduction
import Combinatorics.BalancedRyser.Local.LocalFourEventProbability
import Combinatorics.BalancedRyser.Local.LocalFourEventUnion
import Combinatorics.BalancedRyser.Local.LocalFourEventWitnesses
import Combinatorics.BalancedRyser.Local.LocalFourEvents
import Combinatorics.BalancedRyser.Local.LocalHighReuseEndpoint
import Combinatorics.BalancedRyser.Local.LocalInjectionBudget
import Combinatorics.BalancedRyser.Local.LocalInjectionFreeLaw
import Combinatorics.BalancedRyser.Local.LocalInjectionLaw
import Combinatorics.BalancedRyser.Local.LocalNoninjectiveContribution
import Combinatorics.BalancedRyser.Local.LocalPatternEvents
import Combinatorics.BalancedRyser.Local.LocalPrecoverageTransport
import Combinatorics.BalancedRyser.Local.LocalPrescribedGeometry
import Combinatorics.BalancedRyser.Local.LocalQuantitativeAssembly
import Combinatorics.BalancedRyser.Local.LocalSelectedKernel
import Combinatorics.BalancedRyser.Local.LocalSmallReuseAssembly
import Combinatorics.BalancedRyser.Local.LocalSpecificationEncoding
import Combinatorics.BalancedRyser.Local.LocalSpecificationProbability
import Combinatorics.BalancedRyser.Local.LocalSpecificationTransport
import Combinatorics.BalancedRyser.Local.LocalTiming
import Combinatorics.BalancedRyser.Local.LocalTwoReuseEndpoint
import Combinatorics.BalancedRyser.Local.LocalTwoReuseMean
import Combinatorics.BalancedRyser.Local.LocalTwoReuseUsedEvents
import Combinatorics.BalancedRyser.Local.LocalUnusedEventBridge
import Combinatorics.BalancedRyser.Local.LocalUnusedOffsetProbability
import Combinatorics.BalancedRyser.Local.LocalUnusedTripleProbability
import Combinatorics.BalancedRyser.Local.LocalUsedEventMean
import Combinatorics.BalancedRyser.Local.LocalUsedEventTiming
import Combinatorics.BalancedRyser.Local.LocalUsedEventUnion
import Combinatorics.BalancedRyser.Local.LocalUsedFreshMean
import Combinatorics.BalancedRyser.Local.OneReuseDecomposition
import Combinatorics.BalancedRyser.Local.PartialAlignment
import Combinatorics.BalancedRyser.Local.ReuseGlobalExtension
import Combinatorics.BalancedRyser.Local.ReuseScheduleBounds
import Combinatorics.BalancedRyser.Local.ReuseSourceWitness
import Combinatorics.BalancedRyser.Probability.Assembly
import Combinatorics.BalancedRyser.Probability.AtypicalLines
import Combinatorics.BalancedRyser.Probability.BoundedDrift
import Combinatorics.BalancedRyser.Probability.ConditionalMGFStep
import Combinatorics.BalancedRyser.Probability.ConditionalMultiplicity
import Combinatorics.BalancedRyser.Probability.ConditionalOrderLaw
import Combinatorics.BalancedRyser.Probability.CoreRepresentativeEquivalence
import Combinatorics.BalancedRyser.Probability.CountingExposureKernel
import Combinatorics.BalancedRyser.Probability.CountingJointLaw
import Combinatorics.BalancedRyser.Probability.CoverCountingExposure
import Combinatorics.BalancedRyser.Probability.CylinderUnionBound
import Combinatorics.BalancedRyser.Probability.DriftUnionBound
import Combinatorics.BalancedRyser.Probability.EqualityPatternOrdering
import Combinatorics.BalancedRyser.Probability.ExactMultiplicity
import Combinatorics.BalancedRyser.Probability.ExposureInterleaving
import Combinatorics.BalancedRyser.Probability.ExposureMeshLimits
import Combinatorics.BalancedRyser.Probability.ExposurePrefixCard
import Combinatorics.BalancedRyser.Probability.ExposureSchedule
import Combinatorics.BalancedRyser.Probability.ExposureScheduleOrder
import Combinatorics.BalancedRyser.Probability.FiniteCenteredPatternLemmas
import Combinatorics.BalancedRyser.Probability.FiniteConditionalAveraging
import Combinatorics.BalancedRyser.Probability.FiniteDependencyRank
import Combinatorics.BalancedRyser.Probability.FiniteFixedLaw
import Combinatorics.BalancedRyser.Probability.FiniteKernelPotential
import Combinatorics.BalancedRyser.Probability.ForwardDependencyExtraction
import Combinatorics.BalancedRyser.Probability.FourCycle
import Combinatorics.BalancedRyser.Probability.FreshDoublePrescription
import Combinatorics.BalancedRyser.Probability.FreshRandomWitness
import Combinatorics.BalancedRyser.Probability.FreshTupleConstraints
import Combinatorics.BalancedRyser.Probability.FreshWitnessConditional
import Combinatorics.BalancedRyser.Probability.FreshWitnessCounting
import Combinatorics.BalancedRyser.Probability.FullyExposedTargets
import Combinatorics.BalancedRyser.Probability.GlobalRootConditioning
import Combinatorics.BalancedRyser.Probability.IndependentTrials2
import Combinatorics.BalancedRyser.Probability.IndependentTrials3
import Combinatorics.BalancedRyser.Probability.LogTail
import Combinatorics.BalancedRyser.Probability.MainAssembly
import Combinatorics.BalancedRyser.Probability.NearCoverLimit
import Combinatorics.BalancedRyser.Probability.PMFConditioningMap
import Combinatorics.BalancedRyser.Probability.PatternAllowedEventTails
import Combinatorics.BalancedRyser.Probability.PatternAllowedGate
import Combinatorics.BalancedRyser.Probability.PatternAllowedSourceTails
import Combinatorics.BalancedRyser.Probability.PatternConditionalMean
import Combinatorics.BalancedRyser.Probability.PatternExposureBoundary
import Combinatorics.BalancedRyser.Probability.PatternExposureIdentities
import Combinatorics.BalancedRyser.Probability.PatternGate
import Combinatorics.BalancedRyser.Probability.PatternLabelRestriction
import Combinatorics.BalancedRyser.Probability.PatternMoments
import Combinatorics.BalancedRyser.Probability.PatternMomentsLemmas
import Combinatorics.BalancedRyser.Probability.PatternSourceTails
import Combinatorics.BalancedRyser.Probability.PatternTailAsymptotics
import Combinatorics.BalancedRyser.Probability.PermutationExposureMean
import Combinatorics.BalancedRyser.Probability.PointEdgeInjective
import Combinatorics.BalancedRyser.Probability.RobustNearCover
import Combinatorics.BalancedRyser.Probability.RootChildCount
import Combinatorics.BalancedRyser.Probability.RootChildDependence
import Combinatorics.BalancedRyser.Probability.RootSuccessAsymptotics
import Combinatorics.BalancedRyser.Probability.ScheduledCountingExposure
import Combinatorics.BalancedRyser.Probability.ScheduledCountingLaw
import Combinatorics.BalancedRyser.Probability.ScheduledMarksBridge
import Combinatorics.BalancedRyser.Probability.SectionAssembly
import Combinatorics.BalancedRyser.Probability.SelectedExperimentLaw
import Combinatorics.BalancedRyser.Probability.SelectedSuccessMass
import Combinatorics.BalancedRyser.Probability.SizeThreshold
import Combinatorics.BalancedRyser.Probability.SlotEdges2
import Combinatorics.BalancedRyser.Probability.StoppedIncrements
import Combinatorics.BalancedRyser.Probability.SurplusAcyclic
import Combinatorics.BalancedRyser.Probability.TailConditioning2
import Combinatorics.BalancedRyser.Probability.TailProductBounds
import Combinatorics.BalancedRyser.Probability.UncoveredExchange
import Combinatorics.BalancedRyser.Probability.UnexposedTupleLaw
import Combinatorics.BalancedRyser.Probability.UniformKernel
import Combinatorics.BalancedRyser.Probability.UnusedOffsetAveraging
import Combinatorics.BalancedRyser.Probability.WitnessCounting
import Combinatorics.BalancedRyser.Profiles.ConditionalOrderDetection
import Combinatorics.BalancedRyser.Profiles.MarkedExposureNumerics
import Combinatorics.BalancedRyser.Profiles.ProfileClassLimits
import Combinatorics.BalancedRyser.Profiles.ProfileClassMargin
import Combinatorics.BalancedRyser.Profiles.ProfileCompactness
import Combinatorics.BalancedRyser.Profiles.ProfileCountingAssembly
import Combinatorics.BalancedRyser.Profiles.ProfileCountingEndpoint
import Combinatorics.BalancedRyser.Profiles.ProfileDetectionConcentration
import Combinatorics.BalancedRyser.Profiles.ProfileDetectionNull
import Combinatorics.BalancedRyser.Profiles.ProfileDetectionSource
import Combinatorics.BalancedRyser.Profiles.ProfileFiniteMarks
import Combinatorics.BalancedRyser.Profiles.ProfileFiniteScheduledLemmas
import Combinatorics.BalancedRyser.Profiles.ProfileGridDetection
import Combinatorics.BalancedRyser.Profiles.ProfileGridProducts
import Combinatorics.BalancedRyser.Profiles.ProfileLimitLaws
import Combinatorics.BalancedRyser.Profiles.ProfileMarginalContinuity
import Combinatorics.BalancedRyser.Profiles.ProfileMarginalLimitTV
import Combinatorics.BalancedRyser.Profiles.ProfileMarginalLimits
import Combinatorics.BalancedRyser.Profiles.ProfileMarkedError
import Combinatorics.BalancedRyser.Profiles.ProfileMarkedOrders
import Combinatorics.BalancedRyser.Profiles.ProfileMarksLimit
import Combinatorics.BalancedRyser.Profiles.ProfileOrderComplements
import Combinatorics.BalancedRyser.Profiles.ProfilePoissonLemmas
import Combinatorics.BalancedRyser.Profiles.ProfileScheduledApproximation
import Combinatorics.BalancedRyser.Profiles.ProfileScheduledMargin
import Combinatorics.BalancedRyser.Profiles.ProfileScheduledMarks
import Combinatorics.BalancedRyser.Profiles.ProfileSourceMarkLiminf
import Combinatorics.BalancedRyser.Profiles.ProfileSourceMarkLimit
import Combinatorics.BalancedRyser.Profiles.ProfileTargetExclusion
import Combinatorics.BalancedRyser.Profiles.ProfileWitnessPayment
import Combinatorics.BalancedRyser.Profiles.RobustFromProfileCounting
import Combinatorics.BalancedRyser.Profiles.UniformDetectionMargin
import Combinatorics.BalancedRyser.Profiles.WitnessDetection
import Combinatorics.BalancedRyser.Selection.CensoredDrift
import Combinatorics.BalancedRyser.Selection.DistinctInitialOccupancy
import Combinatorics.BalancedRyser.Selection.InitialOccupancyUniform
import Combinatorics.BalancedRyser.Selection.OccupancyClassVisibility
import Combinatorics.BalancedRyser.Selection.ProfileOccupancy2
import Combinatorics.BalancedRyser.Selection.RobustOccupancyAssembly
import Combinatorics.BalancedRyser.Selection.SelectionAuxiliaryConcentration
import Combinatorics.BalancedRyser.Selection.SelectionCensorMassBounds
import Combinatorics.BalancedRyser.Selection.SelectionCensorProbability
import Combinatorics.BalancedRyser.Selection.SelectionCensoredJumps
import Combinatorics.BalancedRyser.Selection.SelectionCensoring
import Combinatorics.BalancedRyser.Selection.SelectionConcentrationAsymptotics
import Combinatorics.BalancedRyser.Selection.SelectionConcentrationUniform
import Combinatorics.BalancedRyser.Selection.SelectionConditionedLaw
import Combinatorics.BalancedRyser.Selection.SelectionDraw
import Combinatorics.BalancedRyser.Selection.SelectionEndpoint
import Combinatorics.BalancedRyser.Selection.SelectionFirstAbortFinal
import Combinatorics.BalancedRyser.Selection.SelectionLineCylinder
import Combinatorics.BalancedRyser.Selection.SelectionOccupancyAgreement
import Combinatorics.BalancedRyser.Selection.SelectionOccupancyUniform
import Combinatorics.BalancedRyser.Selection.SelectionPostabort
import Combinatorics.BalancedRyser.Selection.SelectionProcessOccupancy
import Combinatorics.BalancedRyser.Selection.SelectionProcessThinning
import Combinatorics.BalancedRyser.Selection.SelectionSourceConcentration
import Combinatorics.BalancedRyser.Selection.SelectionState
import Combinatorics.BalancedRyser.Selection.SelectionSuccessBound
import Combinatorics.BalancedRyser.Selection.SelectionSuccessUniform
import Combinatorics.BalancedRyser.Selection.SelectionTailCheck
import Combinatorics.BalancedRyser.Selection.SelectionTailPotential
import Combinatorics.BalancedRyser.Selection.SelectionUniformAssembly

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
