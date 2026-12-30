import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.Splitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.HeisenbergPart01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.GrowthAndVanishing.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.OperatorsOnTranslate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.Descent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.EigensectionsInKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.NonvanishingOnLine
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportInvariants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.Main

namespace AbsoluteGrothendieck.TransportRankOne
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem transportedAction_holds₄_atEveryPrime : TransportedActionAtEveryPrime p := Tra.transportedActionReduction_holds₃_atEveryPrime p SenSplittingMarkedGroup.galoisDataGivesSenOperator_holds_atEveryPrime (SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds_atEveryPrime p)

theorem divisionLeadingForm_holds₂_atEveryPrime : PowerSeriesDivisionStepAtEveryPrime p := Div.division_by_logarithms_atEveryPrime p (torsionTranslationRingHom_main p)

theorem senMatrixOnTorsionFibre_holds_atEveryPrime : SenMatrixOnTorsionFibreAtEveryPrime p := TorsionPointFibre₂.torsionFibreMatrixImplication_holds_atEveryPrime p GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂_atEveryPrime (torsionTranslationRingHom_main p)

theorem transportFlatness_holds_atEveryPrime : TransportFlatnessAtEveryPrime p := Fl.transportFlatnessReduction_holds_atEveryPrime p (torsionTranslationRingHom_main p) (divisionLeadingForm_holds₂_atEveryPrime p) (senMatrixOnTorsionFibre_holds_atEveryPrime p)

theorem transportPreservesMultiplicity_of_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hS : SenOperatorChangeOfSectionAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p)
    (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) : TransportPreservesMultiplicityAtEveryPrime p := Tra.transport_preserves_multiplicity_and_eta_atEveryPrime p hEx hFun hO hS hC hH hN (transportedAction_holds₄_atEveryPrime p)

theorem transportsAndPairsExist_of_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hE : EmbeddingStatement p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hS : SenOperatorChangeOfSectionAtEveryPrime p)
    (hC : ClassesOfPointAtEveryPrime p) (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) (hSt : StepPropertiesAtEveryPrime p) : TransportsAndPairsExistAtEveryPrime p :=
  Pair.transportsAndPairs_reduction_atEveryPrime p hEx hE hC hSt GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂_atEveryPrime (transportPreservesMultiplicity_of_atEveryPrime p hEx hFun hO hS hC hH hN)

theorem noUniversalUnramifiedNorm_of_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hF : EtaBoundByIndex p)
    (hC : ClassesOfPointAtEveryPrime p) (hH : EtaExistsUnique p) : NoUniversalUnramifiedNormAtEveryPrime p :=
  have hD : DerivationStep p := Der.transportDerivationReduction_holds p hFun hI hO hF hH GaussFieldAbelConverse.integralGeneratorDifferentBound_holds
  S0.sz_S0_atEveryPrime (EigensectionSubspace.eigensection_SG1 p hFun) (EigensectionSubspace.eigensection_SG2 p hFun hD) hEx hFun hO hC hH GaussFieldAbelConverse.etaFormProperties_holds₂ (torsionTranslationRingHom_main p) (transportedAction_holds₄_atEveryPrime p)
    (divisionLeadingForm_holds₂_atEveryPrime p) (Res.transportGenerationReduction_holds_atEveryPrime p hEx (torsionTranslationRingHom_main p)) (Cof.unramifiedNormReduction_holds_atEveryPrime p hEx (torsionTranslationRingHom_main p) (senMatrixOnTorsionFibre_holds_atEveryPrime p)) (transportFlatness_holds_atEveryPrime p) hD

theorem levelChainCofinal_of_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hF : EtaBoundByIndex p)
    (hC : ClassesOfPointAtEveryPrime p) (hH : EtaExistsUnique p) : CofinalityStatementAtEveryPrime p := Cof.cofinality_holds_atEveryPrime p hEx (noUniversalUnramifiedNorm_of_atEveryPrime p hEx hFun hI hO hF hC hH)

theorem levelEtaRankOne_of_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hE : EmbeddingStatement p) (hFun : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p)
    (hF : EtaBoundByIndex p) (hS : SenOperatorChangeOfSectionAtEveryPrime p) (hA : TwistedActionsDiscIdentityAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p)
    (hU : ClassesEqOnTorsionTranslatesAtEveryPrime p) (hSt : StepPropertiesAtEveryPrime p) (hIso : KernelClassesInvariantAtEveryPrime p) : LevelEtaRankOneAtEveryPrime p :=
  Res.periodMapRank_reduction_atEveryPrime p hEx hH hC GaussFieldAbelConverse.Mx.isometric_embedding_extension GaussFieldAbelConverse.limitOfKummerMaps_holds₂ GaussFieldAbelConverse.etaFormProperties_holds₂
    (ConvergesOnOpenPolydisc₂.coverOperatorsImplication_of_descent_of_memKer_atEveryPrime (FormDescentKernel.h2_Desc_atEveryPrime hEx) (FormDescentKernel.eigensectionMemKerOnTranslate_holds_atEveryPrime hEx hFun hO hC (torsionTranslationRingHom_main p) hH) hEx hFun hO hC hU hA hIso
      (transportsAndPairsExist_of_atEveryPrime p hEx hE hFun hO hS hC hH hN hSt) (transportedAction_holds₄_atEveryPrime p) (torsionTranslationRingHom_main p)
      (Cof.heisenberg_invariantCharacterReduction_holds_atEveryPrime p hEx (noUniversalUnramifiedNorm_of_atEveryPrime p hEx hFun hI hO hF hC hH)))
    (CupProductCoboundary.cupProductCoboundaryImplication_holds_atEveryPrime hEx hFun hF GaussFieldAbelConverse.Mx.isometric_embedding_extension)

end AbsoluteGrothendieck.TransportRankOne
