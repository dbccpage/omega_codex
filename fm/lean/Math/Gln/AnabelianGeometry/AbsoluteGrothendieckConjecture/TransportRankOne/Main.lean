import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportInvariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.HeisenbergPart01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.NonvanishingOnLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.GrowthAndVanishing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.MinorOfValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.OperatorsOnTranslate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.EigensectionsInKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator

namespace AbsoluteGrothendieck.TransportRankOne
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem torsionTranslationRingHom_main : TorsionTranslationRingHom p := Res.torsionTranslationRingHom_holds p
theorem transportedAction_holds₄ : TransportedAction p := Tra.transportedActionReduction_holds₃ p SenSplittingMarkedGroup.galoisDataGivesSenOperator_holds (SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds p)
theorem divisionLeadingForm_holds₂ : PowerSeriesDivisionStep p := Div.division_by_logarithms p (torsionTranslationRingHom_main p)
theorem senMatrixOnTorsionFibre_holds : SenMatrixOnTorsionFibre p := TorsionPointFibre₂.torsionFibreMatrixImplication_holds p GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂ (torsionTranslationRingHom_main p)
theorem transportFlatness_holds : TransportFlatness p := Fl.transportFlatnessReduction_holds p (torsionTranslationRingHom_main p) (divisionLeadingForm_holds₂ p) (senMatrixOnTorsionFibre_holds p)

theorem transportPreservesMultiplicity_of (hEx : GenusZeroDataExist p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hS : SecAuxiliaryStatement p) (hC : ClassesOfPoint p)
    (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) : TransportPreservesMultiplicity p := Tra.transport_preserves_multiplicity_and_eta p hEx hFun hO hS hC hH hN (transportedAction_holds₄ p)

theorem transportsAndPairsExist_of (hEx : GenusZeroDataExist p) (hE : EmbeddingStatement p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hS : SecAuxiliaryStatement p)
    (hC : ClassesOfPoint p) (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) (hSt : StepProperties p) : TransportsAndPairsExist p :=
  Pair.transportsAndPairs_reduction p hEx hE hC hSt GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂ (transportPreservesMultiplicity_of p hEx hFun hO hS hC hH hN)

theorem noUniversalUnramifiedNorm_of (hEx : GenusZeroDataExist p) (hFun : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hF : EtaBoundByIndex p)
    (hC : ClassesOfPoint p) (hH : EtaExistsUnique p) : NoUniversalUnramifiedNorm p :=
  have hD : DerivationStep p := Der.transportDerivationReduction_holds p hFun hI hO hF hH GaussFieldAbelConverse.integralGeneratorDifferentBound_holds
  S0.sz_S0 (EigensectionSubspace.eigensection_SG1 p hFun) (EigensectionSubspace.eigensection_SG2 p hFun hD) hEx hFun hO hC hH GaussFieldAbelConverse.etaFormProperties_holds₂ (torsionTranslationRingHom_main p) (transportedAction_holds₄ p)
    (divisionLeadingForm_holds₂ p) (Res.transportGenerationReduction_holds p hEx (torsionTranslationRingHom_main p)) (Cof.unramifiedNormReduction_holds p hEx (torsionTranslationRingHom_main p) (senMatrixOnTorsionFibre_holds p)) (transportFlatness_holds p) hD

theorem levelChainCofinal_of (hEx : GenusZeroDataExist p) (hFun : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hF : EtaBoundByIndex p)
    (hC : ClassesOfPoint p) (hH : EtaExistsUnique p) : CofinalityStatement p := Cof.cofinality_holds p hEx (noUniversalUnramifiedNorm_of p hEx hFun hI hO hF hC hH)

theorem levelEtaRankOne_of (hEx : GenusZeroDataExist p) (hE : EmbeddingStatement p) (hFun : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p)
    (hF : EtaBoundByIndex p) (hS : SecAuxiliaryStatement p) (hA : TwistedActionsDiscIdentity p) (hC : ClassesOfPoint p) (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p)
    (hU : ClassesEqOnTorsionTranslates p) (hSt : StepProperties p) (hIso : KernelClassesInvariant p) : LevelEtaRankOne p :=
  Res.periodMapRank_reduction p hEx hH hC GaussFieldAbelConverse.Mx.isometric_embedding_extension GaussFieldAbelConverse.limitOfKummerMaps_holds₂ GaussFieldAbelConverse.etaFormProperties_holds₂
    (ConvergesOnOpenPolydisc₂.coverOperatorsImplication_of_descent_of_memKer (FormDescentKernel.h2_Desc hEx) (FormDescentKernel.eigensectionMemKerOnTranslate_holds hEx hFun hO hC (torsionTranslationRingHom_main p) hH) hEx hFun hO hC hU hA hIso
      (transportsAndPairsExist_of p hEx hE hFun hO hS hC hH hN hSt) (transportedAction_holds₄ p) (torsionTranslationRingHom_main p)
      (Cof.heisenberg_invariantCharacterReduction_holds p hEx (noUniversalUnramifiedNorm_of p hEx hFun hI hO hF hC hH)))
    (CupProductCoboundary.cupProductCoboundaryImplication_holds hEx hFun hF GaussFieldAbelConverse.Mx.isometric_embedding_extension)

end AbsoluteGrothendieck.TransportRankOne
