import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.LocalTheorems
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.ConstantTermVanishing
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsGeometric.TorusHeights
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.RightTranslationTrace
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.FiniteDimensionality
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.LevelFixedVectors
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.TotallyRealFields
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.HolomorphicVectorWeight
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.KFiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.SatakeParameterBound
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.IteratedIntegration
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.SL2InvariantCuspForms
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.SchurMultiplicityOne
section
namespace QuaternionJacquetLanglands.Z
theorem satakeTransformFacts_holds : SatakeTransformFacts := S3.satakeTransformFacts_of_smoothOperatorCalculus SimpleTraceFormula.operatorDatum
theorem tensorSmoothing_holds₂ : AutomorphicRepresentationsGL.StrongMultiplicityOne₃ := SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob
theorem key : KeyProposition := key_proof characterIndependenceAtLevel_holds tensorFunctionTrace_holds₂ U.flG satakeTransformFacts_holds SimpleTraceFormula.iwahoriDoubleCosetTrace_holds SimpleTraceFormula.cone SimpleTraceFormula.soft
theorem weightTwoOfHolomorphic_holds₂ : WeightTwoOfHolomorphic := RotationCasimirLemmas.weightTwoOfHolomorphic_holds RankinSelbergTheory.Main.ms
theorem quaternionSatakeParameters_holds : QuaternionSatakeParameters := SatakeParameterBound₂.quaternionSatakeParameters_of U.ss U.one U.flG satakeTransformFacts_holds SimpleTraceFormula.iwahoriDoubleCosetTrace_holds SimpleTraceFormula.operatorDatum
variable (hv : CuspidalHolomorphicVectors) (lv : ConstantTermVanishingFamily) (el : EllipticClassMatching) (d3 : HolomorphicConstituents) (G : GT.Main)
include hv
theorem holomorphicForms_finiteDimensional : HolomorphicFormsFiniteDimensional := CompactOperatorEigenspace.holomorphicForms_finiteDimensional_of hv tensorSmoothing_holds massConvolution_holds pairConvolutionClosed_holds abelMultiplicativity_holds softR productGroupSeparation_holds compatibleMeasuresExist_holds SimpleTraceFormula.adm SimpleTraceFormula.soft
theorem hss : HolomorphicFormsSemisimple := CompactOperatorEigenspace.hss (holomorphicForms_finiteDimensional hv) hv massConvolution_holds softR productGroupSeparation_holds compatibleMeasuresExist_holds SimpleTraceFormula.soft
theorem spec : GL2SpectralSide := spec_main sup hv prod tensorSmoothing_holds massConvolution_holds chain chain2 abelMultiplicativity_holds pairConvolutionClosed_holds softR SimpleTraceFormula.adm SimpleTraceFormula.soft
include lv el
theorem ti : HeckeTraceIdentity := RightTranslationTraceIdentity.ti (CuspidalKernelTraces.cuspidalKernelTraceIdentity_of_cocompactLattice compatibleMeasuresExist_holds massConvolution_holds productGroupSeparation_holds lv1 prod tensorSmoothing_holds (spec hv) quaternionSpectralSide_holds
  (geom weightedGeometricSide_holds cutoffBasicProperties_holds cut van cls el SimpleTraceFormula.AP_holds SimpleTraceFormula.soft U.quaternion_lattice_cocompact SimpleTraceFormula.qm' softR) pairConvolutionClosed_holds softR U.quaternion_lattice_cocompact SimpleTraceFormula.twistedKernelTraceFormula_holds SimpleTraceFormula.adm SimpleTraceFormula.traceCalculus_holds SimpleTraceFormula.soft)
  lv NaturalCharacterExpressions.signProductSymmetricExpansion_holds abelSurjectivity_holds satakeTransformFacts_holds softR SimpleTraceFormula.soft
include d3 G
theorem jlt : GlobalJacquetLanglands ∧ JacquetLanglandsIso ∧ QuaternionMultiplicityOne := HolomorphicFormsSubspace.main key
  (traceIdentityOnModels_of (ti hv lv el) alpha satakeTransformFacts_holds tensorFunctionTrace_holds₂ (hss hv) (holomorphicForms_finiteDimensional hv) U.ss SimpleTraceFormula.operatorDatum SimpleTraceFormula.iwahoriBruhat SimpleTraceFormula.soft) (hss hv) weightTwoOfHolomorphic_holds₂ (KFiniteVectors₂.holomorphicOfWeightTwo_of_adelicGroupProperties G SimpleTraceFormula.soft) d3 quaternionSatakeParameters_holds
  U.ss U.flG U.one tensorSmoothing_holds₂ RankinSelbergTheory.Main.js RankinSelbergTheory.Main.sha (SatakeParameterBound₂.ucc (KFiniteVectors₂.holomorphicOfWeightTwo_of_adelicGroupProperties G SimpleTraceFormula.soft) satakeTransformFacts_holds SimpleTraceFormula.operatorDatum SimpleTraceFormula.cuspidalModelComparison_holds SimpleTraceFormula.soft) SimpleTraceFormula.iwahoriBruhat SimpleTraceFormula.soft
theorem jlM : M.JacquetLanglandsWeightTwo := AdelicQuaternionEmbedding.jl (CorrespondenceIsomorphism.iso_main (jlt hv lv el d3 G).1 (jlt hv lv el d3 G).2.1 (jlt hv lv el d3 G).2.2 (hss hv) weightTwoOfHolomorphic_holds₂
  (KFiniteVectors₂.holomorphicOfWeightTwo_of_adelicGroupProperties G SimpleTraceFormula.soft) d3 U.ss U.flG tensorSmoothing_holds₂ U.one) (hss hv) (holomorphicForms_finiteDimensional hv) SimpleTraceFormula.soft
end QuaternionJacquetLanglands.Z
end
section
namespace QuaternionJacquetLanglands.Z
theorem hvec : CuspidalHolomorphicVectors := TensorFunctionIntegrals.hvec SimpleTraceFormula.soft softR prod tensorSmoothing_holds inj hol chain chain2 RealMatrixTestFunctions.convolutionDerivative_holds unipotentInvariance_holds₂
theorem lv2 : ConstantTermVanishingFamily := ConstantTermVanishing₂.lv2 satakeTransformFacts_holds softR
theorem ellipticClassMatching_holds : EllipticClassMatching := EllipticClassComparison.ellipticClassMatching_of_ellipticOrbitalIntegrals ell cls U.quaternion_lattice_cocompact SimpleTraceFormula.soft SimpleTraceFormula.AP_holds SimpleTraceFormula.qm' SimpleTraceFormula.qt SimpleTraceFormula.qp softR
theorem holomorphicConstituents_holds : HolomorphicConstituents := QuaternionJacquetLanglands.holomorphicConstituents_of_semisimple softR hol RealMatrixTestFunctions.convolutionDerivative_holds abelMultiplicativity_holds pairConvolutionClosed_holds massConvolution_holds compatibleMeasuresExist_holds hvec (hss hvec) (holomorphicForms_finiteDimensional hvec) U.flG SimpleTraceFormula.soft SimpleTraceFormula.cuspidalModelComparison_holds
theorem traceId : HeckeTraceIdentity := ti hvec lv2 ellipticClassMatching_holds
theorem jacquetLanglands_and_multiplicityOne_of_main (G : GT.Main) : GlobalJacquetLanglands ∧ JacquetLanglandsIso ∧ QuaternionMultiplicityOne := jlt hvec lv2 ellipticClassMatching_holds holomorphicConstituents_holds G
theorem gjG (G : GT.Main) : QuaternionToGL2Transfer := (jacquetLanglands_and_multiplicityOne_of_main G).1.gj
theorem jiG (G : GT.Main) : GL2ToQuaternionTransfer := (jacquetLanglands_and_multiplicityOne_of_main G).2.1.ji
theorem m1G (G : GT.Main) : M1 := (jacquetLanglands_and_multiplicityOne_of_main G).2.2.m1
theorem jlG (G : GT.Main) : M.JacquetLanglandsWeightTwo := jlM hvec lv2 ellipticClassMatching_holds holomorphicConstituents_holds G
theorem jacquetLanglands_statement_of_main (G : GT.Main) : IndependentRestatement.Statement := SchurMultiplicityOne.statement (jlG G) U.ss U.alg U.cls
end QuaternionJacquetLanglands.Z
end
