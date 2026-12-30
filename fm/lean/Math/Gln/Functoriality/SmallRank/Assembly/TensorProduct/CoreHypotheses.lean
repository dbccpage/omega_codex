import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.BaseCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.DescentStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.TypesUnderTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.ClozelConjugation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.IrreducibilityCorollary
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.EigenformCharacter
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLiftsIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.TypeEquationsFromCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MainTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.AutomorphicTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.MultisetTilings
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.DatumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.TypeToForm
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MembershipDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IsotypicSpan
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CoefficientTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.DatumConstruction
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.Torsion
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SystemOfLevels
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.Main
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Main
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CellExtension
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.FromShimuraVariety
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.TwistedInvolution
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.TypeOperator
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Main
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Congruences
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.CharacterExtension
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.InertialCharacters
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.TowerScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.SelfTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.RationalFieldTower
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.HeckeMatrices
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.ConjugateUnramifiedTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InfinitelyManySplitPlaces
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.Main
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.RankinSelbergData
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalConverse
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.OneField
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Main
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.ConverseForInduction
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.ShiftedData
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Main
import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.ConvergenceNonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModifiedFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
section
namespace AutomorphicTensorProduct.CoreHypothesesAssembly
structure Open : Prop where
  SC_HasCoh : _root_.UnitarySimilitudeShimura.HasCoh
  BaseChangeCore : _root_.BaseChangeAndInduction.QuadraticBaseChangeDatum.QuadraticLiftFromSplitPlace
theorem rankinSelberg_jacquetShalika : _root_.RankinSelbergTheory.JacquetShalikaBound₂ := (RankinSelbergTheory.Main.all).1
theorem rankinSelberg_partial : _root_.RankinSelbergTheory.Part := (RankinSelbergTheory.Main.all).2.1
theorem rankinSelberg_entire : _root_.RankinSelbergTheory.Ent := (RankinSelbergTheory.Main.all).2.2.1
theorem rankinSelberg_functionalEquation : _root_.RankinSelbergTheory.GlobalFunctionalEquation₂ := (RankinSelbergTheory.Main.all).2.2.2.1
theorem rankinSelberg_godementJacquet : _root_.RankinSelbergTheory.GodementJacquetGammaFactor := RankinSelbergTheory.GodementJacquetArchimedean.godementJacquetGammaFactor_holds
theorem rankinSelberg_multiplicativity : _root_.RankinSelbergTheory.ArchMultiplicativityGLnGL2 := (RankinSelbergTheory.Main.all).2.2.2.2.2.1
theorem gammaFactor_stability : _root_.BaseChangeAndInduction.UniformPairGammaStability := BaseChangeAndInduction.stab
theorem rankinSelberg_first_hypothesis : _root_.RankinSelbergTheory.Sha := (RankinSelbergTheory.Main.all).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem globalization_holds₂ : _root_.BaseChangeAndInduction.Glob := BaseChangeAndInduction.CuspFormLocalComponents₂.glob' rankinSelberg_first_hypothesis
theorem gammaComparisonOfEqualSatake_holds : _root_.AutomorphicTensorProduct.GammaComparisonOfEqualSatake := BaseChangeAndInduction.gammaComparison_oneField_of_functionalEquation rankinSelberg_functionalEquation rankinSelberg_partial globalization_holds₂
theorem weakProductFinitePlacesNonunitary_holds : _root_.BaseChangeAndInduction.GammaComparisonNonunitary := BaseChangeAndInduction.gammaComparisonNonunitary_of_functionalEquation rankinSelberg_functionalEquation rankinSelberg_partial globalization_holds₂
theorem weakProductFinitePlacesNonunitary_holds₂ : _root_.AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary := AutomorphicTensorProduct.lemGN_of_lemGN weakProductFinitePlacesNonunitary_holds
theorem SP_gammaComparisonOverExtensions : _root_.BaseChangeAndInduction.GammaComparisonOverExtensions := BaseChangeAndInduction.gammaComparisonOverExtensions_of_functionalEquation rankinSelberg_functionalEquation rankinSelberg_partial globalization_holds₂
theorem EN_supportCharsFromGamma : _root_.AutomorphicTensorProduct.SupportCharsFromGamma := BaseChangeAndInduction.supportCharsFromGamma_holds
theorem SP_unitaryIsobaricStrongMultiplicityOne : _root_.BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂
theorem exponent_finite_place_holds : _root_.BaseChangeAndInduction.LocalExponentBounds := BaseChangeAndInduction.Main.exponentBounds_holds
theorem weakLiftFormalProperties_holds : _root_.BaseChangeAndInduction.WeakLiftFormalProperties := BaseChangeAndInduction.Main.wOps
theorem lifting_first_property_holds : _root_.BaseChangeAndInduction.P1 := BaseChangeAndInduction.Main.p1
theorem local_normalization_property_holds : _root_.BaseChangeAndInduction.WeakLiftNonSplitProperties := BaseChangeAndInduction.Main.locN
theorem rankinSelberg_auxiliary_hypothesis : _root_.RankinSelbergTheory.ArchimedeanComponentProperty := RankinSelbergTheory.H.MS_holds
theorem rankinSelberg_second_hypothesis : _root_.RankinSelbergTheory.H2 := RankinSelbergTheory.UnitaryExponents.h2 rankinSelberg_auxiliary_hypothesis
theorem archimedean_property_holds : _root_.BaseChangeAndInduction.Arch := BaseChangeAndInduction.Main.arch rankinSelberg_second_hypothesis rankinSelberg_godementJacquet rankinSelberg_auxiliary_hypothesis
theorem unitary_group_lift_holds : _root_.UnitaryBaseChange.ULiftK := UnitaryBaseChange.uLift SP_unitaryIsobaricStrongMultiplicityOne globalization_holds₂ rankinSelberg_auxiliary_hypothesis rankinSelberg_second_hypothesis
theorem conv_holds₂ : _root_.AutomorphicTensorProduct.Conv := UnitaryConverseTheorem.convergence_of_unitaryLift unitary_group_lift_holds
theorem locNZ_holds : _root_.RankinSelbergTheory.LocalFactorsHaveNoPoles₂ := (RankinSelbergTheory.Main.all).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem twist_property_holds : _root_.BaseChangeAndInduction.TwistComponentsAgree := BaseChangeAndInduction.Main.twC rankinSelberg_second_hypothesis
theorem padNice_holds : _root_.BaseChangeAndInduction.PadNice := BaseChangeAndInduction.Pn.padNice globalization_holds₂ rankinSelberg_first_hypothesis rankinSelberg_partial rankinSelberg_entire locNZ_holds rankinSelberg_functionalEquation twist_property_holds
theorem epsFin_holds : _root_.BaseChangeAndInduction.EpsFin := BaseChangeAndInduction.Pn.epsFin globalization_holds₂ rankinSelberg_first_hypothesis
theorem converse_theorem_holds : _root_.BaseChangeAndInduction.ConverseTheoremClassForm := BaseChangeAndInduction.classConverseTheorem_of_padding conv_holds₂ globalization_holds₂ exponent_finite_place_holds padNice_holds epsFin_holds
theorem weak_baseChange_holds : _root_.BaseChangeAndInduction.BCw := (BaseChangeAndInduction.Main.cm converse_theorem_holds).1
theorem weak_automorphicInduction_holds : _root_.BaseChangeAndInduction.AIw := (BaseChangeAndInduction.Main.cm converse_theorem_holds).2.1
theorem baseChange_descent_holds : _root_.BaseChangeAndInduction.Desc := (BaseChangeAndInduction.Main.cm converse_theorem_holds).2.2.1
theorem local_support_property_holds : _root_.BaseChangeAndInduction.WeakLiftSplitExactness := (BaseChangeAndInduction.Main.cm converse_theorem_holds).2.2.2
theorem places_holds₂ : _root_.AutomorphicTensorProduct.Places := AutomorphicTensorProduct.places
theorem supercuspidalGlobalisation_holds : _root_.BaseChangeAndInduction.SupercuspidalGlobalisation := BaseChangeAndInduction.Main.supercuspidalGlobalisation_holds₃
theorem local_baseChange_second_holds : _root_.BaseChangeAndInduction.LocBC2 := BaseChangeAndInduction.locBC2 SP_gammaComparisonOverExtensions globalization_holds₂ weakLiftFormalProperties_holds lifting_first_property_holds places_holds₂ supercuspidalGlobalisation_holds weak_baseChange_holds weak_automorphicInduction_holds
theorem local_baseChange_holds : _root_.BaseChangeAndInduction.LocalBaseChangeOfSupports := AutomorphicTensorProduct.local_baseChange_of_variant local_baseChange_second_holds
theorem tame_generalLinear_holds : _root_.BaseChangeAndInduction.TameGL := BaseChangeAndInduction.Main.tameGL
theorem rankinSelberg_third_hypothesis : _root_.RankinSelbergTheory.H3 := RankinSelbergTheory.Main.h3
theorem RS_pole : _root_.RankinSelbergTheory.Pole' := (RankinSelbergTheory.Main.all).2.2.2.2.2.2.2.1
theorem rankinSelbergPoleEitherOrder_holds : _root_.AutomorphicTensorProduct.RankinSelbergPoleEitherOrder := AutomorphicTensorProduct.rankinSelbergPoleEitherOrder_of_pole RS_pole
theorem tensorProduct_hypotheses_of (O : Open) : _root_.AutomorphicTensorProduct.In := ⟨rankinSelberg_jacquetShalika, rankinSelberg_partial, rankinSelberg_entire, rankinSelberg_functionalEquation, rankinSelberg_godementJacquet, rankinSelberg_multiplicativity, gammaFactor_stability, gammaComparisonOfEqualSatake_holds, weakProductFinitePlacesNonunitary_holds₂, SP_gammaComparisonOverExtensions, EN_supportCharsFromGamma, SP_unitaryIsobaricStrongMultiplicityOne, globalization_holds₂, exponent_finite_place_holds, weakLiftFormalProperties_holds, lifting_first_property_holds, local_normalization_property_holds, archimedean_property_holds, converse_theorem_holds, twist_property_holds, weak_baseChange_holds, weak_automorphicInduction_holds, baseChange_descent_holds, local_support_property_holds, local_baseChange_holds, tame_generalLinear_holds, local_baseChange_second_holds, rankinSelberg_third_hypothesis, rankinSelbergPoleEitherOrder_holds⟩
theorem infBC_holds : _root_.BaseChangeAndInduction.InfinitesimalCharacterOfLifts := BaseChangeAndInduction.Main.archimedeanBaseChange_of_godementJacquet rankinSelberg_godementJacquet rankinSelberg_auxiliary_hypothesis
theorem lifting_first_hypotheses_hold : _root_.PolarisedDeformation.IsobaricInputs := PolarisedDeformation.inS SP_unitaryIsobaricStrongMultiplicityOne globalization_holds₂ exponent_finite_place_holds weakLiftFormalProperties_holds lifting_first_property_holds local_normalization_property_holds weak_baseChange_holds weak_automorphicInduction_holds local_support_property_holds local_baseChange_holds infBC_holds baseChange_descent_holds local_baseChange_second_holds supercuspidalGlobalisation_holds
theorem LR_Ud_fieldConditionImpliesCM : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.FieldConditionImpliesCM := TameTaylorWilesSystems.UnitaryDatumConstruction₂.placesAndPrimesCM_holds
theorem unitaryDatum_dictionary_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.PlacePrimeDictionary := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict
theorem unitary_group_existence_holds : _root_.UnitaryBaseChange.ExB := TameTaylorWilesSystems.M.exB
theorem LR_Soft1 : _root_.TameTaylorWilesSystems.HighestWeightDatumExists := TameTaylorWilesSystems.highestWeightDatumExists₂
theorem LR_Soft2 : _root_.TameTaylorWilesSystems.HyperspecialFrameExists := TameTaylorWilesSystems.soft2
theorem TR_localJacquetLanglandsTransfer : _root_.SimpleTraceFormula.LocalJacquetLanglandsTransfer := BaseChangeAndInduction.Main.localJacquetLanglandsTransfer_holds
theorem unitaryDatum_lattice_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.Lat := TameTaylorWilesSystems.UnitaryDatumConstruction₂.lat
theorem unitaryDatum_torsion_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.Tors := TameTaylorWilesSystems.UnitaryDatumConstruction₂.tors
theorem unitaryDatum_coefficients_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.Coef := TameTaylorWilesSystems.UnitaryDatumConstruction₂.coef
theorem UB_unitaryBaseChangeAscent : _root_.UnitaryBaseChange.UnitaryBaseChangeAscent := (UnitaryBaseChange.main SP_unitaryIsobaricStrongMultiplicityOne globalization_holds₂ rankinSelberg_auxiliary_hypothesis rankinSelberg_second_hypothesis).1
theorem LR_Soft3 : _root_.TameTaylorWilesSystems.FormsLeSupConstituents := TameTaylorWilesSystems.soft3'
theorem unitaryDatum_auxiliary_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.ConstituentContainingType := TameTaylorWilesSystems.soft4''
theorem unitaryDatumSpanning_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.UnitaryDatumSpanning := TameTaylorWilesSystems.UnitaryDatumConstruction₂.unitaryDatumSpanning₂ UB_unitaryBaseChangeAscent LR_Soft3 unitaryDatum_auxiliary_holds
theorem unitaryDatum_local_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.UnitaryDatumLocal := TameTaylorWilesSystems.UnitaryDatumConstruction₂.locP
theorem unitaryDatum_global_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.UnitaryDatumGlobal := TameTaylorWilesSystems.UnitaryDatumConstruction₂.globP TR_localJacquetLanglandsTransfer
theorem unitaryDatum_membership_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.MemP := TameTaylorWilesSystems.UnitaryDatumConstruction₂.unitaryDatumMembership
theorem UB_unitaryBaseChangeDescent : _root_.UnitaryBaseChange.UnitaryBaseChangeDescent := (UnitaryBaseChange.main SP_unitaryIsobaricStrongMultiplicityOne globalization_holds₂ rankinSelberg_auxiliary_hypothesis rankinSelberg_second_hypothesis).2.1
theorem lifting_auxiliary_first_holds : _root_.PolarisedDeformation.K.Lo := PolarisedDeformation.IsobaricInputs.lo lifting_first_hypotheses_hold
theorem unitaryDatum_descent_holds : _root_.TameTaylorWilesSystems.UnitaryDatumConstruction₂.UnitaryDatumDescent₂ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.unitaryDatumDescent UB_unitaryBaseChangeDescent lifting_auxiliary_first_holds
theorem LR_T_definiteUnitaryDatumExists : _root_.TameTaylorWilesSystems.T.DefiniteUnitaryDatumExists := TameTaylorWilesSystems.UnitaryDatumConstruction₂.unitaryDatumExists_of_components LR_Ud_fieldConditionImpliesCM unitaryDatum_dictionary_holds unitary_group_existence_holds LR_Soft1 LR_Soft2 TR_localJacquetLanglandsTransfer unitaryDatum_lattice_holds unitaryDatum_torsion_holds unitaryDatum_coefficients_holds unitaryDatumSpanning_holds unitaryDatum_local_holds unitaryDatum_global_holds unitaryDatum_membership_holds unitaryDatum_descent_holds
theorem parahoricToSphericalLevelPos_holds : _root_.UnitarySimilitudeShimura.ParahoricToSphericalLevelPos := UnitarySimilitudeShimura.parahoricToSphericalLevel'
theorem SC_StSoft : _root_.UnitarySimilitudeShimura.StSoft := UnitarySimilitudeShimura.stSoft
theorem SC_EExt : _root_.UnitarySimilitudeShimura.ExtensionToSimilitudeGroup := UnitarySimilitudeShimura.eExt SC_StSoft
theorem SC_ShVar : _root_.UnitarySimilitudeShimura.ShVar := UnitaryShimuraModels.shVar
theorem SC_GA1 (O : Open) : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary := UnitarySimilitudeShimura.galoisRepWeightZeroUnitary_of_parahoricToSpherical parahoricToSphericalLevelPos_holds SC_EExt O.SC_HasCoh SC_ShVar
theorem unitary_multiplicity_one_holds₂ : _root_.UnitaryBaseChange.Mult1U := (UnitaryBaseChange.main SP_unitaryIsobaricStrongMultiplicityOne globalization_holds₂ rankinSelberg_auxiliary_hypothesis rankinSelberg_second_hypothesis).2.2.1
theorem UB_unitaryBasicFacts : _root_.UnitaryBaseChange.UnitaryBasicFacts := AutomorphicTensorProduct.ubsoft
theorem unitary_clozel_holds : _root_.UnitaryBaseChange.ClozelU := (UnitaryBaseChange.main SP_unitaryIsobaricStrongMultiplicityOne globalization_holds₂ rankinSelberg_auxiliary_hypothesis rankinSelberg_second_hypothesis).2.2.2.1
theorem SC_unitaryBaseChangeInputs (O : Open) : _root_.UnitarySimilitudeShimura.UnitaryBaseChangeInputs := ⟨UB_unitaryBaseChangeDescent, unitary_multiplicity_one_holds₂, UB_unitaryBasicFacts, unitary_group_existence_holds, unitary_clozel_holds⟩
theorem SC_Cl_Soft4p : _root_.UnitarySimilitudeShimura.Cl.Soft4' := AutomorphicTensorProduct.soft4c
theorem fieldConstructions_holds : _root_.AutomorphicTensorProduct.Fl := AutomorphicTensorProduct.fl
theorem SC_galoisRepOfCuspidalGL (O : Open) : _root_.UnitarySimilitudeShimura.GaloisRepOfCuspidalGL := UnitarySimilitudeShimura.galoisRep_cuspidal_GL_of_unitary (SC_GA1 O) (SC_unitaryBaseChangeInputs O) SC_Cl_Soft4p (tensorProduct_hypotheses_of O) fieldConstructions_holds
theorem galois_representation_property_of (O : Open) : _root_.PolarisedDeformation.GaloisRepresentationAtSplitPlace := PolarisedDeformation.gAL (SC_galoisRepOfCuspidalGL O)
theorem LR_T_galoisWeilCompatibility (O : Open) : _root_.TameTaylorWilesSystems.T.GaloisWeilCompatibility := PolarisedDeformation.galoisWeilCompatibility_of_galoisRepOfCuspidalGL (SC_galoisRepOfCuspidalGL O)
theorem LR_T_AutOf (O : Open) : _root_.TameTaylorWilesSystems.T.AutOf := TameTaylorWilesSystems.A.autOf (galois_representation_property_of O) (LR_T_galoisWeilCompatibility O) globalization_holds₂
theorem lifting_auxiliary_second_of (O : Open) : _root_.PolarisedDeformation.K.At := PolarisedDeformation.IsobaricInputs.attachedRepresentation_of_galois lifting_first_hypotheses_hold (galois_representation_property_of O)
theorem LI_minimalTaylorWilesSystem (O : Open) : _root_.PolarisedDeformation.MinimalTaylorWilesSystem := TameTaylorWilesSystems.A.sys1 LR_T_definiteUnitaryDatumExists (LR_T_AutOf O) (lifting_auxiliary_second_of O) lifting_auxiliary_first_holds globalization_holds₂
theorem LR_T_interpolationModPower : _root_.TameTaylorWilesSystems.T.InterpolationModPower := TameTaylorWilesSystems.interpolationModPower_holds
theorem fieldConstructions_statement_holds : _root_.PolarisedDeformation.K.Fl := PolarisedDeformation.flMain
theorem lifting_baseChange_existence_holds : _root_.PolarisedDeformation.K.BaseChangeExistsAlongTower := PolarisedDeformation.IsobaricInputs.baseChangeExists_holds lifting_first_hypotheses_hold
theorem lifting_auxiliary_third_holds : _root_.PolarisedDeformation.K.Up := PolarisedDeformation.IsobaricInputs.up lifting_first_hypotheses_hold
theorem unitaryCuspSmallCentres_holds₂ : _root_.AutomorphicTensorProduct.UnitaryCuspSmallCentres := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global globalization_holds₂ exponent_finite_place_holds
theorem LI_iharaAvoidanceSystems (O : Open) : _root_.PolarisedDeformation.IharaAvoidanceSystems := TameTaylorWilesSystems.A.iharaAvoidanceSystems_of_global LR_T_definiteUnitaryDatumExists (LR_T_AutOf O) LR_T_interpolationModPower (LR_T_galoisWeilCompatibility O) (lifting_auxiliary_second_of O) lifting_auxiliary_first_holds fieldConstructions_statement_holds lifting_baseChange_existence_holds lifting_auxiliary_third_holds unitaryCuspSmallCentres_holds₂ globalization_holds₂
theorem lifting_auxiliary_fourth_of (O : Open) : _root_.PolarisedDeformation.G4 := TameTaylorWilesSystems.g4 LR_T_definiteUnitaryDatumExists (LR_T_AutOf O) LR_T_interpolationModPower (lifting_auxiliary_second_of O) lifting_auxiliary_first_holds globalization_holds₂ fieldConstructions_statement_holds lifting_baseChange_existence_holds lifting_auxiliary_third_holds
theorem LI_iwahoriTamePrincipalCongruence : _root_.PolarisedDeformation.IwahoriTamePrincipalCongruence := TameTaylorWilesSystems.M.iwahoriTamePrincipalCongruence₂ UB_unitaryBaseChangeAscent UB_unitaryBaseChangeDescent TR_localJacquetLanglandsTransfer lifting_auxiliary_first_holds globalization_holds₂ fieldConstructions_statement_holds unitaryCuspSmallCentres_holds₂
theorem lifting_auxiliary_fifth_holds : _root_.PolarisedDeformation.W2 := TameTaylorWilesSystems.M.w2 UB_unitaryBaseChangeAscent UB_unitaryBaseChangeDescent TR_localJacquetLanglandsTransfer lifting_auxiliary_first_holds globalization_holds₂ fieldConstructions_statement_holds unitaryCuspSmallCentres_holds₂
theorem sp_holds₂ : _root_.PolarisedDeformation.da.Sp := PolarisedDeformation.IsobaricInputs.sp lifting_first_hypotheses_hold
theorem typeImpliesSupercuspidal_holds : _root_.PolarisedDeformation.kb.TypeImpliesSupercuspidal := PolarisedDeformation.kb3.typeImpliesSupercuspidal_of_globalisation sp_holds₂ local_baseChange_second_holds fieldConstructions_statement_holds supercuspidalGlobalisation_holds
theorem typeUnramifiedTwist_holds : _root_.PolarisedDeformation.kb.TypeUnramifiedTwist := PolarisedDeformation.kb3.typeUnramifiedTwist_of_locBC2 sp_holds₂ local_baseChange_second_holds
theorem SP_depthZeroTypeSupercuspidal : _root_.BaseChangeAndInduction.DepthZeroTypeSupercuspidal := BaseChangeAndInduction.depthZeroTypeSupercuspidal_of_unramifiedTwist SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds local_normalization_property_holds weak_baseChange_holds local_support_property_holds typeImpliesSupercuspidal_holds typeUnramifiedTwist_holds
theorem characterScalarProductTower_hy_of_open (O : Open) : _root_.BaseChangeAndInduction.CharacterScalarProductTower.Hy := ⟨SP_unitaryIsobaricStrongMultiplicityOne, weakLiftFormalProperties_holds, local_normalization_property_holds, weak_baseChange_holds, local_support_property_holds⟩
theorem core_grunwaldWangPrimeDegreeSplit_holds : _root_.AutomorphicTensorProduct.GrunwaldWangPrimeDegreeSplit := AutomorphicTensorProduct.grunwaldWangPrimeDegreeSplit_of_places places_holds₂
theorem local_division_property_holds : _root_.BaseChangeAndInduction.DivLoc := BaseChangeAndInduction.divLoc
theorem cubic_baseChange_local_holds (O : Open) : _root_.BaseChangeAndInduction.B3l := BaseChangeAndInduction.b3l (characterScalarProductTower_hy_of_open O) lifting_auxiliary_third_holds core_grunwaldWangPrimeDegreeSplit_holds local_baseChange_second_holds globalization_holds₂ exponent_finite_place_holds local_division_property_holds unitary_clozel_holds SP_depthZeroTypeSupercuspidal
theorem lifting_initial_case_of (O : Open) : _root_.PolarisedDeformation.Seed := PolarisedDeformation.IsobaricInputs.seed lifting_first_hypotheses_hold (galois_representation_property_of O)
theorem division_property_holds : _root_.SimpleTraceFormula.DivisionAlgebraUnitsProperties := SimpleTraceFormula.div
theorem LI_K_baseChangeSupercuspidalSplit : _root_.PolarisedDeformation.K.BaseChangeSupercuspidalSplit := PolarisedDeformation.IsobaricInputs.baseChangeSupercuspidalSplit_holds lifting_first_hypotheses_hold
theorem cubic_baseChange_of (O : Open) : _root_.BaseChangeAndInduction.B3c := BaseChangeAndInduction.b3c (cubic_baseChange_local_holds O) SP_depthZeroTypeSupercuspidal (lifting_initial_case_of O) TR_localJacquetLanglandsTransfer division_property_holds fieldConstructions_statement_holds lifting_auxiliary_third_holds lifting_auxiliary_first_holds LI_K_baseChangeSupercuspidalSplit SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds local_normalization_property_holds weak_baseChange_holds local_support_property_holds
theorem LI_clozelAlgebraicConjugates : _root_.PolarisedDeformation.ClozelAlgebraicConjugates := PolarisedDeformation.cLZ unitary_clozel_holds
theorem LR_C6_H63 (O : Open) : _root_.TameTaylorWilesSystems.SupercuspidalCongruence.IrreducibilityHypothesis := TameTaylorWilesSystems.SupercuspidalCongruence.h63 UB_unitaryBaseChangeAscent UB_unitaryBaseChangeDescent TR_localJacquetLanglandsTransfer SP_depthZeroTypeSupercuspidal (cubic_baseChange_of O) (galois_representation_property_of O) LI_clozelAlgebraicConjugates (lifting_auxiliary_second_of O) lifting_auxiliary_first_holds
theorem LI_primeRankTameTypeExistence (O : Open) : _root_.PolarisedDeformation.PrimeRankTameTypeExistence := TameTaylorWilesSystems.SupercuspidalCongruence.primeRankTameTypeExistence_of_irreducibility (LR_C6_H63 O)
theorem LR_T_Rw : _root_.TameTaylorWilesSystems.T.InducedCharacterLiftingRing := TameTaylorWilesSystems.L.rw
theorem LR_T_fontaineLaffailleIrreducible : _root_.TameTaylorWilesSystems.T.FontaineLaffailleIrreducible := TameTaylorWilesSystems.fLirr
theorem lifting_second_hypotheses_of (O : Open) : _root_.PolarisedDeformation.InR := PolarisedDeformation.inR (LI_minimalTaylorWilesSystem O) (LI_iharaAvoidanceSystems O) (lifting_auxiliary_fourth_of O) LI_iwahoriTamePrincipalCongruence lifting_auxiliary_fifth_holds (LI_primeRankTameTypeExistence O) LR_T_Rw LR_T_fontaineLaffailleIrreducible
theorem lifting_hypotheses_bundle_of (O : Open) : _root_.PolarisedDeformation.ChainHypotheses := PolarisedDeformation.chainHypotheses_of_inputs lifting_first_hypotheses_hold (lifting_second_hypotheses_of O) (SC_galoisRepOfCuspidalGL O) unitary_clozel_holds gammaComparisonOfEqualSatake_holds EN_supportCharsFromGamma local_division_property_holds
theorem patching_holds₂ : _root_.BaseChangeAndInduction.PatchI := BaseChangeAndInduction.Main.patchI
theorem tensorProduct_auxiliary_of (O : Open) : _root_.AutomorphicTensorProduct.TT := PolarisedDeformation.ChainHypotheses.tt' (lifting_hypotheses_bundle_of O) weakProductFinitePlacesNonunitary_holds₂ EN_supportCharsFromGamma patching_holds₂
theorem nonvanishing_of_open (O : Open) : _root_.AutomorphicTensorProduct.NonVan := UnitaryConverseTheorem.nonVanU unitary_group_lift_holds (tensorProduct_hypotheses_of O) fieldConstructions_holds
theorem quadraticBaseChangeDatum_splitInf_holds : _root_.BaseChangeAndInduction.QuadraticBaseChangeDatum.SplitInf := BaseChangeAndInduction.QuadraticBaseChangeDatum.splitInf
theorem bc2_of_open (O : Open) : _root_.BaseChangeAndInduction.BC2 := BaseChangeAndInduction.QuadraticBaseChangeDatum.quadraticBaseChange_of_liftFromSplitPlace globalization_holds₂ SP_unitaryIsobaricStrongMultiplicityOne quadraticBaseChangeDatum_splitInf_holds O.BaseChangeCore
theorem arch2_holds : _root_.BaseChangeAndInduction.Arch2 := BaseChangeAndInduction.Main.arch2'
theorem splitF_holds : _root_.AutomorphicTensorProduct.SplitF := AutomorphicTensorProduct.splitF
theorem quadraticBaseChangeDatum_fldQ_holds : _root_.BaseChangeAndInduction.QuadraticBaseChangeDatum.SplitImaginaryQuadraticTowerExists := BaseChangeAndInduction.QuadraticRadicalTower.splitImaginaryQuadraticTower_exists
theorem quadraticBaseChangeDatum_heckeT_holds : _root_.BaseChangeAndInduction.QuadraticBaseChangeDatum.HeckeT := BaseChangeAndInduction.QuadraticRadicalTower.heckeT globalization_holds₂
theorem maass_baseChange_of_open (O : Open) : _root_.BaseChangeAndInduction.MaassBC := BaseChangeAndInduction.QuadraticBaseChangeDatum.maassBC_of (bc2_of_open O) arch2_holds local_normalization_property_holds lifting_first_property_holds globalization_holds₂ exponent_finite_place_holds weakLiftFormalProperties_holds places_holds₂ splitF_holds quadraticBaseChangeDatum_fldQ_holds quadraticBaseChangeDatum_heckeT_holds
theorem core_hypotheses_of_open (O : Open) : _root_.AutomorphicTensorProduct.Core := ⟨(tensorProduct_hypotheses_of O), (tensorProduct_auxiliary_of O), (nonvanishing_of_open O), (maass_baseChange_of_open O)⟩
end AutomorphicTensorProduct.CoreHypothesesAssembly
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.UnramifiedBlockEpsilon
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct Dat)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AutomorphicTensorProduct.TowerSupportLifts (SegmentPoleCount localFactorPoleOrder₂ oL_eq_PO_of_segments)
variable {n N : ℕ}
theorem unr_blk {k : CharactersWithLocalConditions.Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} (f : SymplecticTransfer.Fam n v) (hU : f.Unr) (i) :
    ∃ y, cl (x := ptV k v) (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))) = ch (nu (ptV k v) y) := by
  have g : (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))).Good := AutomorphicRepresentationsGL.Lc.good_reidx _ (AutomorphicComparison.sq_good _)
  have d : dm (cl (x := ptV k v) (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) = 1 := by
    rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g, Fintype.card_fin]
    have : Subsingleton (f.β.B i) := ⟨fun a b => Subtype.ext (hU.1 (a.2.trans b.2.symm))⟩
    have p1 := LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B (β := f.β) i
    have p2 := Fintype.card_le_one_iff_subsingleton.2 this
    omega
  obtain ⟨χ, hc, e⟩ := BaseChangeAndInduction.exists_charClass_of_dim_eq_one d
  have s0 : (AutomorphicComparison.squareIntegrableRep (f.δ i)).Sph := by
    have := (f.δ i).irr.1
    obtain ⟨y, y0⟩ := exists_ne (0 : (f.δ i).V)
    exact ⟨y, y0, fun u hu => by
      have := hU.2 i u hu
      show (f.δ i).π u y = y
      rw [this]; rfl⟩
  have s1 : (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))).Sph := (AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV k v) _).2 s0
  rw [BaseChangeAndInduction.ch] at e
  obtain ⟨e', T⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e.symm
  have s2 : (LocalCoefficients.chr (ptV k v) χ).Sph := AutomorphicRepresentationsGL.Red.sph_iso (x := ptV k v) T ((AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV k v) e').2 s1)
  obtain ⟨y, y0, hy⟩ := s2
  have ur : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar χ := fun u hu => Units.ext (smul_left_injective ℂ y0 (by
    have := hy (Matrix.GeneralLinearGroup.scalar _ u) (SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => by
      rw [Subsingleton.elim i j]; exact (congrArg _ (Matrix.diagonal_apply_eq _ _)).trans_le hu.le,
      (congrArg _ ((Matrix.det_unique _).trans (Matrix.diagonal_apply_eq _ _))).trans hu⟩)
    have a : (LocalCoefficients.chr (ptV k v) χ).π (Matrix.GeneralLinearGroup.scalar _ u) y = ((χ (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar _ u)) : ℂˣ) : ℂ) • y := rfl
    rw [a, AutomorphicRepresentationsGL.det_scalar', Fintype.card_fin, pow_one] at this
    exact this.trans (one_smul _ _).symm))
  obtain ⟨w, rfl⟩ := BaseChangeAndInduction.Ai.unr_nu ur
  exact ⟨w, e.symm⟩
theorem eps_ae (I : AutomorphicTensorProduct.In) {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {b0 : ℝ} (φ : AutomorphicTensorProduct.Datum S n b0)
    (τ : Cusp k (Fin N)) (hN : 0 < N) (P Pd ε) (hL : φ.HasRankinSelbergLocalFactors τ P Pd ε) (t : ℂ) :
    (Function.mulSupport fun v => ∏ i, ε v i (t + φ.z v i)).Finite := by
  have hS := AutomorphicTensorProduct.CoreHypothesesAssembly.rankinSelberg_first_hypothesis
  obtain ⟨P0, Pd0, ε0, J⟩ := BaseChangeAndInduction.Ai.localFactors_ex' I.glob τ (BaseChangeAndInduction.Pn.one k) hN one_pos
  obtain ⟨F, hF, -⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin hS hN one_pos J
  have h1 : {v : SymplecticTransfer.Pf k S | ¬ (φ.fam v).Unr}.Finite := φ.unr
  have h2 : {v : SymplecticTransfer.Pf k S | v.1 ∈ F}.Finite := F.finite_toSet.preimage Subtype.val_injective.injOn
  refine (h1.union h2).subset fun v hv => ?_
  by_contra c
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at c
  apply hv
  refine Finset.prod_eq_one fun i _ => ?_
  obtain ⟨g, w, G, -, -, -⟩ := I.glob k N τ v.1 hN
  obtain ⟨y, e⟩ := unr_blk (φ.fam v) c.1 i
  have d := gd0 G hN g w (φ.fam v) i (hL v i)
  rw [e] at d
  have u := BaseChangeAndInduction.G.uniq_aux G d (.inl (BaseChangeAndInduction.Pn.gammaData_unramified_shift hS τ hN J v.1 y))
  rw [u.2.2, hF v.1 c.2]; rfl
section nz
variable {x : Pt} {ψ : AddChar x.K Circle}
theorem lp_nz (G : GoodPsi x ψ) {b : Cl x} (hb : 0 < dm b ∧ IsGenericClass ψ b) {Nb : Multiset (Cl x × ℕ)} (sb : IsUnlinkedSegmentProduct b Nb) (sm : Sm Nb)
    {p : Cl x × ℕ} (cu : Cu p.1) {b0 : ℝ} (hp : -b0 ≤ nx p.1) {s : ℂ} (hs : b0 + 2 ≤ s.re) : evq x.v (InverseLocalLPolynomial ψ b (qs p)) s ≠ 0 := by
  have one := lp_one G hb.1 (dm_qs_pos cu) hb.2 (gp_qs_of_goodPsi G cu)
  have n0 : InverseLocalLPolynomial ψ b (qs p) ≠ 0 := by intro h; simp [h] at one
  intro e
  have c2 : (InverseLocalLPolynomial ψ b (qs p)).rootMultiplicity ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = SegmentPoleCount Nb {p} s :=
    oL_eq_PO_of_segments G hb.1 (dm_qs_pos cu) hb.2 (gp_qs_of_goodPsi G cu) sb (isUnlinkedSegmentProduct_qs_singleton cu) s
  have r : 0 < (InverseLocalLPolynomial ψ b (qs p)).rootMultiplicity ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) := (Polynomial.rootMultiplicity_pos n0).2 e
  have z : SegmentPoleCount Nb {p} s = 0 := by
    rw [poleOrder_eq_sum_segmentPair]
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨p0, m0, rfl⟩ := Multiset.mem_map.1 hy
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    refine Finset.sum_eq_zero fun i hi => BaseChangeAndInduction.twistDualCount_eq_zero_iff.2 ?_
    intro a ha d hd e'
    obtain rfl := Multiset.mem_singleton.1 ha
    obtain rfl := Multiset.mem_singleton.1 hd
    have c0 := (AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sm p0 m0)
    have h := congrArg nx e'
    rw [BaseChangeAndInduction.Cv.exponent_twist_nu c0.1, AutomorphicTensorProduct.nx_thc_eq_neg cu] at h
    have i' : (i : ℝ) ≤ p0.2 ∧ (i : ℝ) ≤ p.2 := by
      have := Finset.mem_range.1 hi
      constructor <;> (norm_cast; omega)
    have re : (s + ((p0.2 + p.2 : ℂ) / 2 - i)).re = s.re + ((p0.2 + p.2 : ℝ) / 2 - i) := by simp
    rw [re] at h
    have := abs_lt.1 c0.2
    linarith [this.1, i'.1, i'.2]
  omega
theorem nz_loc (G : GoodPsi x ψ) (hN : 0 < N) {τ : Rp (GLv (Fin N) x.v)} (gτ : τ.Good) (wτ : Generic τ ψ)
    (sm : ∃ Nb, IsUnlinkedSegmentProduct (cl τ) Nb ∧ Sm Nb) (f : SymplecticTransfer.Fam n x.v) (z : Fin f.β.r → ℂ) {b0 : ℝ} (hb : ∀ i, |(z i).re| ≤ b0)
    {P Pd : Fin f.β.r → ℂ[X]} {ε : Fin f.β.r → ℂ → ℂ} (hL : ∀ i, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))) ψ (P i) (Pd i) (ε i))
    {s : ℂ} (hs : b0 + 2 ≤ s.re) : (∏ i, evq x.v (P i) (s + z i)) ≠ 0 ∧ (∏ i, evq x.v (Pd i) (s - z i)) ≠ 0 := by
  obtain ⟨Nb, sb, sm⟩ := sm
  have o := ob hN gτ wτ
  have ot := BaseChangeAndInduction.Cv.posGeneric_contragredient G o
  have sb' := sb.isUnlinkedSegmentProduct_dual_class o.1
  have sm' : Sm (Nb.map fun p => (mirrorClass p.1, p.2)) := AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.2 fun p hp => by
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hp
    have c := AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sm t ht
    exact ⟨c.1.dualClass_supercuspidal, by rw [AutomorphicTensorProduct.nx_thc_eq_neg c.1, abs_neg]; exact c.2⟩
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => ?_, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
  · obtain ⟨p, cu, e, hx⟩ := blk f z i
    have d := gammaData_squareIntegrable_twist G hN gτ wτ f i (z i) (hL i)
    rw [← Ld.evalQPowNeg_shift, ← AutomorphicTensorProduct.lp_eq G d, ← e]
    exact lp_nz G o sb sm cu (by rw [hx]; linarith [(abs_le.1 (hb i)).1]) hs
  · obtain ⟨p, cu, e, hx⟩ := blk f z i
    have d := gammaData_squareIntegrable_twist G hN gτ wτ f i (z i) (hL i)
    rw [sub_eq_add_neg, ← Ld.evalQPowNeg_shift, ← AutomorphicTensorProduct.lp_dual G d, ← e, ← qs_thc_eq_thc_qs (p := p) cu]
    exact lp_nz G ot sb' sm' cu.dualClass_supercuspidal (by
      show -b0 ≤ nx (mirrorClass p.1)
      rw [AutomorphicTensorProduct.nx_thc_eq_neg cu, hx]; linarith [(abs_le.1 (hb i)).2]) hs
end nz
end CyclicBaseChange.UnramifiedBlockEpsilon
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open AutomorphicTensorProduct CharactersWithLocalConditions
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction
theorem UnramifiedBlockEpsilon.irr_at {n : ℕ} {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} (G : GoodPsi (ptV k v) (ψv v)) (f : SymplecticTransfer.Fam n v)
    (z : Fin f.β.r → ℂ) (h : AutomorphicRepresentationsGL.IrrFn (f.InducedFamilySpace z)) : ∀ Q ≤ f.FamilyWhittakerModel (ψv v) z, SymplecticTransfer.IsRightInvariantSpace Q → Q = ⊥ ∨ Q = f.FamilyWhittakerModel (ψv v) z := by
  obtain ⟨Λ, hΛ⟩ := UnitaryLift.Fl.gl_jac G.1 G.2 f
  exact fun Q hQ hR => UnramifiedBlockEpsilon.whittakerModel_irreducible hΛ h Q hQ hR
theorem genD (I : AutomorphicTensorProduct.In) : GenericConstituentReplacement := by
  intro k _ _ n T l b0 φ B hn hNice
  have n0 : 0 < n := hn
  have hN : 0 < 2 * n + 1 := by omega
  have loc : ∀ w : SymplecticTransfer.Pf k T.S, ∃ (f' : SymplecticTransfer.Fam n w.1) (z' : Fin f'.β.r → ℂ), (Antitone fun i => (z' i).re) ∧
      (∀ i, |(z' i).re| ≤ b0) ∧ (∀ i, ∃ j, (φ.z w j).re ≤ (z' i).re) ∧
      (w.1 ∈ B → ∀ Q ≤ f'.FamilyWhittakerModel (ψv w.1) z', SymplecticTransfer.IsRightInvariantSpace Q → Q = ⊥ ∨ Q = f'.FamilyWhittakerModel (ψv w.1) z') ∧
      (w.1 ∉ B ∨ f'.Unr → f' = φ.fam w ∧ HEq z' (φ.z w)) ∧
      ∀ (N : ℕ) (τ : Cusp k (Fin N)), 0 < N → ∃ R Rd, UnramifiedBlockEpsilon.LR (τ.loc w.1) (φ.fam w) f' (φ.z w) z' R Rd ∧
        (w.1 ∉ B → R = 1 ∧ Rd = 1) := fun w => by
    have G : GoodPsi (ptV k w.1) (ψv w.1) := WeilDeligneTheory.F.psi_good _
    by_cases c : w.1 ∈ B ∧ ¬ IrrAt φ w
    · obtain ⟨f', z', a1, a2, a3, a4, a5⟩ := UnramifiedBlockEpsilon.loc_new (x := ptV k w.1) G n0 (φ.fam w) (φ.z w)
      refine ⟨f', z', a1, fun i => ?_, fun i => ?_, fun _ => UnramifiedBlockEpsilon.irr_at G f' z' a3, ?_, fun N τ hN' => ?_⟩
      · obtain ⟨j, j', h1, h2⟩ := a2 i
        exact abs_le.2 ⟨(abs_le.1 (φ.bd w j)).1.trans h1, h2.trans (abs_le.1 (φ.bd w j')).2⟩
      · exact let ⟨j, _, h, _⟩ := a2 i; ⟨j, h⟩
      · rintro (h | h)
        · exact absurd c.1 h
        · exact absurd (UnramifiedBlockEpsilon.irr_at G _ _ (a4 h)) c.2
      · obtain ⟨g, wg, -⟩ := I.glob k N τ w.1 hN'
        obtain ⟨R, Rd, h⟩ := a5 N (τ.loc w.1) hN' g wg
        exact ⟨R, Rd, h, fun e => absurd c.1 e⟩
    · refine ⟨φ.fam w, φ.z w, φ.lang w, φ.bd w, fun i => ⟨i, le_rfl⟩, fun h => ?_, fun _ => ⟨rfl, HEq.rfl⟩, fun N τ hN' => ?_⟩
      · by_contra e; exact c ⟨h, e⟩
      · obtain ⟨g, wg, -⟩ := I.glob k N τ w.1 hN'
        exact ⟨1, 1, UnramifiedBlockEpsilon.lr_keep (x := ptV k w.1) G hN' g wg _ _, fun _ => ⟨rfl, rfl⟩⟩
  choose F Z a1 a2 a3 a4 a5 a6 using loc
  have hB : {w : SymplecticTransfer.Pf k T.S | w.1 ∈ B}.Finite := B.finite_toSet.preimage Subtype.val_injective.injOn
  have u : ∀ᶠ w in cofinite, (F w).Unr := by
    filter_upwards [φ.unr, hB.eventually_cofinite_notMem] with w h1 h2
    rw [(a5 w (.inl h2)).1]; exact h1
  let φ' : AutomorphicTensorProduct.Datum T.S n b0 := ⟨F, Z, a1, a2, u⟩
  have core : ∀ τ z, AutomorphicTensorProduct.TwZ T l τ z → ∀ g E, φ.IsFunctionalEquationContinuation τ g E → ∃ Rf : ℂ → ℂ, φ'.IsFunctionalEquationContinuation τ g (fun s => E s * Rf s) := fun τ z hz g E hE => by
    choose R Rd hLR h1 using fun w => a6 w (2 * n + 1) τ hN
    refine ⟨_, UnramifiedBlockEpsilon.functional_equation_of_modified_places (φ' := φ') (B.subtype (· ∉ T.S)) R Rd (fun v hv => h1 v (by simpa using hv)) hLR ?_ ?_ ?_ hE⟩
    · have : ∀ (v : SymplecticTransfer.Pf k T.S) (i : Fin (φ.fam v).β.r), ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v.1) (reindexToFin (AutomorphicComparison.squareIntegrableRep ((φ.fam v).δ i))) (ψv v.1) P Pd ε := fun v i => by
        obtain ⟨g', w', G, d, gp, -⟩ := I.glob k _ τ v.1 hN
        have s := UnramifiedBlockEpsilon.dm_pos_and_GP_squareIntegrableRep (x := ptV k v.1) G (φ.fam v) i
        obtain ⟨P, Pd, ε, h⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G (by rw [d]; exact hN) s.2.1 gp s.2.2
        exact ⟨P, Pd, ε, h.any g' s.1⟩
      choose P Pd ε h using this
      exact ⟨P, Pd, ε, h⟩
    · intro P Pd ε hP v _ s hs
      obtain ⟨g', w', G, -⟩ := I.glob k _ τ v.1 hN
      exact UnramifiedBlockEpsilon.nz_loc (x := ptV k v.1) G hN g' w' (AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global I.glob I.exp k (AutomorphicTensorProduct.cf τ hN) v.1 hz.1) (φ.fam v) (φ.z v) (φ.bd v) (hP v) hs
    · exact fun P Pd ε hP t => UnramifiedBlockEpsilon.eps_ae I φ τ hN P Pd ε hP t
  refine ⟨φ', fun w h => a5 w h, fun w hw => a4 w hw, fun h w i => ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := a3 w i
    exact lt_of_lt_of_le (h w j) hj
  · obtain ⟨g, κ, hg⟩ := hNice
    refine ⟨g, κ, fun τ z hz => ?_⟩
    obtain ⟨E, hE⟩ := hg τ z hz
    obtain ⟨Rf, h⟩ := core τ z hz _ E hE
    exact ⟨_, h⟩
  · intro τ z hz hnv g L hL
    obtain ⟨Rf, h⟩ := core τ z hz g L hL
    exact left_ne_zero_of_mul (show L (1 / 2) * Rf (1 / 2) ≠ 0 from hnv g _ h)
theorem nonvanishingUnramifiedCM_of_order (y : NonvanishingUnramifiedCMOrder) (g : GenericConstituentReplacement) : NonvanishingUnramifiedCM := by
  intro k _ _ n T b0 hU hn hp hb
  obtain ⟨κ0, hκ⟩ := y k n T b0 hU hn hp hb
  refine ⟨κ0, fun l hl φ hNice hLow hAs hInf => ?_⟩
  obtain ⟨B, hB⟩ := hκ l hl
  have hU0 : {w : SymplecticTransfer.Pf k T.S | ¬ (φ.fam w).Unr}.Finite := φ.unr
  obtain ⟨φ', e1, e2, e3, e4, e5⟩ := g k n T l b0 φ ((B ∪ hU0.toFinset.image Subtype.val) ∪
    (B ∪ hU0.toFinset.image Subtype.val).image cv) hn hNice
  set C := B ∪ hU0.toFinset.image Subtype.val
  have cvB : ∀ u, cv u ∈ C ∪ C.image cv → u ∈ C ∪ C.image cv := fun u h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.mem_union.2 (.inr (Finset.mem_image.2 ⟨_, h, AutomorphicTensorProduct.conjPlace_conjPlace₂ u⟩))
    · obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
      have : c = u := by rw [← AutomorphicTensorProduct.conjPlace_conjPlace₂ c, e, AutomorphicTensorProduct.conjPlace_conjPlace₂]
      exact Finset.mem_union.2 (.inl (this ▸ hc))
  have non : ∀ w, ¬ (φ'.fam w).Unr → w.1 ∈ C ∪ C.image cv := fun w h => by
    by_contra c
    have e := (e1 w (.inl c)).1
    rw [e] at h
    exact c (Finset.mem_union.2 (.inl (Finset.mem_union.2 (.inr (Finset.mem_image.2 ⟨w, by simpa using h, rfl⟩)))))
  have H : ∀ w, ((UnitaryLift.ofIsobaricDatum φ').fam w).Unr → (UnitaryLift.ofIsobaricDatum φ').fam w = (UnitaryLift.ofIsobaricDatum φ).fam w ∧ HEq ((UnitaryLift.ofIsobaricDatum φ').z w) ((UnitaryLift.ofIsobaricDatum φ).z w) :=
    fun w h => e1 w (.inr h)
  obtain ⟨τ, z, hz, hnv⟩ := hB φ' e4 (e3 hLow) (UnramifiedBlockEpsilon.asX_of_eq_at_unramified H hAs) (fun ψ => UnramifiedBlockEpsilon.inf_tr H (hInf ψ)) fun w h => e2 w (by
    rcases h with h | h | ⟨w', hw, h⟩
    · exact Finset.mem_union.2 (.inl (Finset.mem_union.2 (.inl h)))
    · exact non w h
    · exact cvB _ (hw ▸ non w' h))
  exact ⟨τ, z, hz, e5 τ z hz hnv⟩
end CyclicBaseChange
end
end
