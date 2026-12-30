import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Patching
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.TaylorWilesSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentComponent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Crystallinity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.PairedSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.LevelRaising
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.RegularComponent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.SplitAbelianExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.PolarisedWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Purity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.SphericalExactWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.HarrisTrick
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.MonodromyLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.HodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AnyWeightComparison
section

namespace AutomorphyLifting.X
open AutomorphicTensorProduct.TensorProductFromCohomology
theorem box : HodgeBoxRingLocalType := boxZ PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimLe PerfectRingCohomology.disj
theorem fil : ExistsAuxiliaryInducedCharacter := existsAuxiliaryInducedCharacter_of_split lifting_auxiliary_first_holds fieldConstructions_unconditional abelianExtensionSplitOverPrimes_holds
theorem hsb : HarrisFillerPairAnyWeight := harrisFillerPairAnyWeight_of_FillW fieldConstructions_unconditional PolarisedDeformation.K.sim fil AutomorphyLifting.T.adT PolarisedDeformation.H.imUp
theorem inW : AbelianAutomorphicInductionAnyWeight := indW_of_inS lifting_first_hypotheses_hold E.at' lifting_auxiliary_third_holds
theorem tyt : TyT := tyT _root_.TameTaylorWilesSystems.tameGal fieldConstructions_unconditional
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
theorem galoisRepresentationExistsOddRank_anyWeight : E.GaloisRepresentationExistsEveryRank := E.galoisRepresentationExistsEveryRank_holds (E.inp s)
theorem udX : E.UnitaryFormsExistEveryRank := E.ud (E.inp s)
theorem crystallineWeightBounds_holds : CrystallineWeightBounds := crystallineWeightBounds_of (Crystallinity.CrystallinityAssembly.crW s) Crystallinity.residually_multiplicity_free_statement
theorem aut : AutOfW := autOfW (galoisRepresentationExistsOddRank_anyWeight s) _root_.TameTaylorWilesSystems.finIdx (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac
  _root_.TameTaylorWilesSystems.T.psi _root_.TameTaylorWilesSystems.T.principalSeriesOfTraces_holds global_property_holds
theorem g4S : G4W := g4W (udX s) (aut s) AutomorphyLifting.LR.interpolation_holds bf E.at' lifting_auxiliary_first_holds global_property_holds fieldConstructions_unconditional lifting_auxiliary_third_holds
theorem s1S : MinimalSystemAnyWeightDeepLevel := minimalSystemAnyWeightDeepLevel_of_finiteIndex (udX s) (aut s) E.taylorWilesSystemExistsEveryRank_holds E.T.out0_holds _root_.TameTaylorWilesSystems.finIdx E.at' global_property_holds fieldConstructions_unconditional
theorem sxS : IharaSystemAnyWeight := iharaSystemAnyWeight_of_iwahoriBlockCharacter (udX s) (aut s) sysTx E.T.out0_holds (g4S s) _root_.TameTaylorWilesSystems.finIdx
  (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac _root_.TameTaylorWilesSystems.T.psi E.at' global_property_holds unitaryCuspSmallCentres_holds _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds
  _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.ParahoricCharacters.blkIw lifting_auxiliary_first_holds
theorem raiseS : LevelRaisingWithDrift := raise patching_local_products (sxS s) uni (patchedSupportRaising_of_coproduct PolarisedDeformation.C.copIrr PolarisedDeformation.C.copFlat) box _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim
  _root_.TameTaylorWilesSystems.chi _root_.TameTaylorWilesSystems.tameGal (galoisRepresentationExistsOddRank_anyWeight s)
theorem first_lifting_unipotent_type_of_spectral : L1U := l1U patching_local_products (sxS s) uni box (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim _root_.TameTaylorWilesSystems.chi
  _root_.TameTaylorWilesSystems.tameGal (galoisRepresentationExistsOddRank_anyWeight s) PerfectRingCohomology.dimLe
theorem first_lifting_any_weight_of_spectral : L1W := l1W RankTwoModularityLifting.LI.patchMain (s1S s) box (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
  (galoisRepresentationExistsOddRank_anyWeight s) E.at' exponent_finite_place_holds
theorem first_lifting_variant_of_spectral : L1A := l1A RankTwoModularityLifting.LI.patchMain (s1S s) (E.cr (E.inp s)) (tameLiftingRingDimension_of_tameGalois _root_.TameTaylorWilesSystems.tameGal) PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta
  PerfectRingCohomology.dimLe (galoisRepresentationExistsOddRank_anyWeight s)
theorem exact_weights_odd_step : ExactWeightsOddStep := exactWeightsOddStep_of_tower (first_lifting_variant_of_spectral s) fil inW AutomorphyLifting.T.adT bf tw (galoisRepresentationExistsOddRank_anyWeight s) E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional
theorem unW : UninductionAnyWeight := unindW lifting_first_hypotheses_hold (galoisRepresentationExistsOddRank_anyWeight s) E.at'
theorem harris_step_any_weight : HsW := hsW (first_lifting_any_weight_of_spectral s) (exact_weights_odd_step s) hsb inW (unW s) wtEx (crystallineWeightBounds_holds s) bf (galoisRepresentationExistsOddRank_anyWeight s) E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds fieldConstructions_unconditional
theorem harris_step_unipotent_type : HsU :=
  hsU (first_lifting_unipotent_type_of_spectral s) (exact_weights_odd_step s) hsb inW (unW s) wtEx (crystallineWeightBounds_holds s) bf (galoisRepresentationExistsOddRank_anyWeight s) E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds tyt fieldConstructions_unconditional global_property_holds
theorem lifting_any_weight : LiftW := anyWeightLifting_of_tower (E.w2 (E.inp s)) (harris_step_any_weight s) (E.tower_descent (E.inp s)) potentiallyIwahoriLevel_holds bf tw E.at' wtEx lifting_auxiliary_third_holds lifting_auxiliary_first_holds
  lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
theorem lifting_monodromy : LiftM := liftM_of (E.w2 (E.inp s)) (raiseS s) (harris_step_unipotent_type s) (crystallineWeightBounds_holds s) (E.tower_descent (E.inp s)) potentiallyIwahoriLevel_holds bf DworkFamily.T.grothendieckQuasiUnipotence_holds
  DworkFamily.T.ju _root_.TameTaylorWilesSystems.tameGal E.at' wtEx lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
theorem lifting_any_weight_cm_field : LiftWF := liftWF_of (lifting_any_weight s) E.upF_holds (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).op4.op1.dn (galoisRepresentationExistsOddRank_anyWeight s) E.at' SP_unitaryIsobaricStrongMultiplicityOne
  weakLiftFormalProperties_holds (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
theorem lifting_monodromy_cm_field : LiftMF := liftMF_of (lifting_monodromy s) E.upF_holds (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).op4.op1.dn (galoisRepresentationExistsOddRank_anyWeight s) E.at' SP_unitaryIsobaricStrongMultiplicityOne
  weakLiftFormalProperties_holds (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
theorem any_weight_main_theorem_of_spectral : SemisimpleAttachedRepresentations := thmB'_of CyclicBaseChange.automorphic_half_thmB0 (UnitaryTraceFormula.SpectralExpansionConsequences.galoisTotallyRealSelfDual₂ s)
end AutomorphyLifting.X
end
section

namespace AutomorphyLifting
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
theorem X.hodgeTate_weights_any_weight : X.HtW := X.htW
  (X.crystallineDistinctWeightsAnyLevel_of_TDim0 RankTwoModularityLifting.LI.patchMain (X.s1S s) X.box (X.crystallineWeightBounds_holds s) (X.tameLiftingRingDimension_of_tameGalois _root_.TameTaylorWilesSystems.tameGal) (X.galoisRepresentationExistsOddRank_anyWeight s)) (X.lifting_any_weight_cm_field s)
  (X.lifting_monodromy_cm_field s) E.upF_holds bf tw E.at' (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) lifting_auxiliary_third_holds PolarisedDeformation.H.imUp TotallyRealFunctoriality.v4
theorem LiftingStatements.lift2S : LiftingStatements.AutomorphyLiftingWeightAndMonodromy := LiftingStatements.automorphyLiftingWeightAndMonodromy_of_liftWF_liftMF (X.lifting_any_weight_cm_field s) (X.lifting_monodromy_cm_field s) (UnitaryTraceFormula.SpectralExpansionConsequences.galW s)
end AutomorphyLifting
end
