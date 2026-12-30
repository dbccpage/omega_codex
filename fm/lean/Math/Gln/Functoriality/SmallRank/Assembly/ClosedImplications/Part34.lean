import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part05
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part06
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part16
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part17
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part29
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part33
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.Q
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.Q.finCMain : H.FinitenessOverCMField := (FurtherClosedImplications.ModularityImplications.H.finC hGA1 hCRe) (UnitaryTraceFormula.spec_of htwistedSpectral) H.hsb
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.Q.fontaineMazurAnyRamification_holds : G.FontaineMazurAnyRamification G.cT := (FurtherClosedImplications.ModularityImplications.G.fontaineMazurAnyRamification_of_potential_automorphy hGA1 hCoh hCRe htwistedSpectral) 24 G.cT (by norm_num) (FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField_cyclotomicIndex hGA1 hSBg)
include hGA1 hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.Q.liftMain : Lift := liftOf khareWintenbergerFixedDet_holds famSMain famWMain ptLMain locVMain (FurtherClosedImplications.ModularityImplications.Q.finCMain hGA1 hCRe htwistedSpectral) G.lgK (FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField hGA1 hSBg)
end TotallyRealModularity.Q
namespace TotallyRealModularity
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.serreBar : SerreBar := Q.serreOf (FurtherClosedImplications.ModularityImplications.Q.liftMain hGA1 hSBg hCRe htwistedSpectral) (FurtherClosedImplications.ModularityImplications.Q.fontaineMazurAnyRamification_holds hGA1 hCoh hSBg hCRe htwistedSpectral) D.largeImageCriterion_holds G.lgK H.twU (FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT hGA1) weightTwoIffInfinitesimalCharacter_holds mdlEx
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.serreBarAll : SerreBarAll :=
  Q.serreAllOf (Q.lift2Of Q.khareWintenbergerFixedDet_holds Q.famSMain Q.famWMain Q.ptLMain (Q.ptTOf2 Q.blochKatoExponential_holds Q.kummerLocalCohomologyValuation_holds) Q.locVMain (FurtherClosedImplications.ModularityImplications.Q.finCMain hGA1 hCRe htwistedSpectral)
    G.lgK (FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField hGA1 hSBg)) (FurtherClosedImplications.ModularityImplications.Q.fontaineMazurAnyRamification_holds hGA1 hCoh hSBg hCRe htwistedSpectral) D.largeImageCriterion_holds H.twU (FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT hGA1) weightTwoIffInfinitesimalCharacter_holds mdlEx
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.serreBarAny : SerreBarAny :=
  Q.serreAnyOf (Q.liftTOf Q.khareWintenbergerFixedDet_holds Q.famSMain Q.famWMain Q.ptLMain (Q.ptTOf2 Q.blochKatoExponential_holds Q.kummerLocalCohomologyValuation_holds) (Q.localPointsFiniteInertiaImplication_holds TotallyRealModularity.minEx)
    (FurtherClosedImplications.ModularityImplications.Q.finCMain hGA1 hCRe htwistedSpectral) G.lgK (FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField hGA1 hSBg)) (FurtherClosedImplications.ModularityImplications.D.fontaineMazur_oddWeight_finiteField hGA1 hCoh hSBg hCRe htwistedSpectral) D.largeImageCriterion_holds G.lgK H.twU (FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT hGA1) weightTwoIffInfinitesimalCharacter_holds mdlEx
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.ResiduallyIrreducible.IrreducibleAssembly
open TotallyRealModularity.G
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.residualPotentialAutomorphyDisjoint_of_curve (c : CurveFrobeniusGenerating) : ResidualPotentialAutomorphyDisjoint := TotallyRealModularity.potAutomorphyDisjointImplication_holds DworkFamily.G.fam₂ D.mon D.dworkFibreDeterminant_holds c (D.wtOf DworkFamily.Z.stk)
  ((FurtherClosedImplications.ModularityImplications.D.seedOf hGA1) DworkFamily.Z.stk (ModusPonensForm.main_theorem_of_hypothesis hGA1) cc) (D.prime_switch_implication (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) (D.residual_automorphy_implication (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) qCh BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂))
  (D.liftingStepReduction_holds (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg) ((FurtherClosedImplications.ModularityImplications.iwahoriLevelBaseChange_of hGA1) (ClosedImplications.AutomorphicImplications.tb0 hGA1)) splitAbsorbingFieldTower_holds RankTwoModularityLifting.uni)
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.fontaineMazur_residually_irreducible_aux_of_curve (c : CurveFrobeniusGenerating) : FontaineMazurIrreducibleFiniteInertia ∧ FontaineMazurIrreducibleAnyRamification := fontaineMazurIrreducibleImplication_holds ((FurtherClosedImplications.LF.X.lifting_any_weight_cm_field hGA1 hCRe) (UnitaryTraceFormula.spec_of htwistedSpectral)) ((FurtherClosedImplications.LF.X.lifting_monodromy_cm_field hGA1 hCRe) (UnitaryTraceFormula.spec_of htwistedSpectral))
  AutomorphyLifting.E.at' (thXOfUnitaryTwistingCharacter_holds existsUnitaryTwistingCharacter_holds) (FurtherClosedImplications.ModularityImplications.G.egW hGA1 hCRe htwistedSpectral) (FurtherClosedImplications.ModularityImplications.G.solW hGA1 hCoh hCRe htwistedSpectral) adqIr baseEx ((FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.residualPotentialAutomorphyDisjoint_of_curve hGA1 hSBg) c) TotallyRealModularity.twBack
include hGA1 hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.liftI (c : CurveFrobeniusGenerating) (bk : Q.BlochKatoExponential) (kh : Q.KummerLocalCohomologyValuation) : GlobalLiftOddIrreducible := TotallyRealModularity.liftIOf Q.khareWintenbergerFixedDet_holds Q.famSMain Q.famWMain Q.ptLMain (Q.ptTOf2 bk kh)
  Q.locVMain (FurtherClosedImplications.ModularityImplications.Q.finCMain hGA1 hCRe htwistedSpectral) adqIr baseEx ((FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.residualPotentialAutomorphyDisjoint_of_curve hGA1 hSBg) c)
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.fontaineMazur_residually_irreducible_of_curve (c : CurveFrobeniusGenerating) : ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime := TotallyRealModularity.fontaineMazurIrreducibleTransfer_holds ((FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.fontaineMazur_residually_irreducible_aux_of_curve hGA1 hCoh hSBg hCRe htwistedSpectral) c).1 ((FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.fontaineMazur_residually_irreducible_aux_of_curve hGA1 hCoh hSBg hCRe htwistedSpectral) c).2 RamanujanSelberg.up
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.serreIrr (c : CurveFrobeniusGenerating) (bk : Q.BlochKatoExponential) (kh : Q.KummerLocalCohomologyValuation) : ResiduallyIrreducibleStatements.SerreIrr := TotallyRealModularity.serreIOf ((FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.liftI hGA1 hSBg hCRe htwistedSpectral) c bk kh) ((FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.fontaineMazur_residually_irreducible_aux_of_curve hGA1 hCoh hSBg hCRe htwistedSpectral) c).2 (FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT hGA1) weightTwoIffInfinitesimalCharacter_holds mdlEx
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.sysW (c : CurveFrobeniusGenerating) : ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular := TotallyRealModularity.sysWOf ((FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.fontaineMazur_residually_irreducible_of_curve hGA1 hCoh hSBg hCRe htwistedSpectral) c).2 (TotallyRealModularity.irrWOf inU)
end TotallyRealModularity.ResiduallyIrreducible.IrreducibleAssembly
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.ResiduallyIrreducible
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.fontaineMazur_residually_irreducible : ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime := (FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.fontaineMazur_residually_irreducible_of_curve hGA1 hCoh hSBg hCRe htwistedSpectral) IrreducibleAssembly.curveFrobeniusGenerating_holds
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.sysW : ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular := (FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.sysW hGA1 hCoh hSBg hCRe htwistedSpectral) IrreducibleAssembly.curveFrobeniusGenerating_holds
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.serreIrr_of (kh : Q.KummerLocalCohomologyValuation) : ResiduallyIrreducibleStatements.SerreIrr := (FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.serreIrr hGA1 hCoh hSBg hCRe htwistedSpectral) IrreducibleAssembly.curveFrobeniusGenerating_holds Q.blochKatoExponential_holds kh
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.serreIrrAny_of (kh : Q.KummerLocalCohomologyValuation) : ResiduallyIrreducibleStatements.SerreIrrAny :=
  TotallyRealModularity.serreAnyIOf (TotallyRealModularity.totallyRealIrreducibleLiftingOf_holds Q.khareWintenbergerFixedDet_holds Q.famSMain Q.famWMain Q.ptLMain (Q.ptTOf2 Q.blochKatoExponential_holds kh) (Q.localPointsFiniteInertiaImplication_holds TotallyRealModularity.minEx)
    (FurtherClosedImplications.ModularityImplications.Q.finCMain hGA1 hCRe htwistedSpectral) IrreducibleAssembly.adqIr IrreducibleAssembly.baseEx ((FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.residualPotentialAutomorphyDisjoint_of_curve hGA1 hSBg) IrreducibleAssembly.curveFrobeniusGenerating_holds)) ((FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.fontaineMazur_residually_irreducible_aux_of_curve hGA1 hCoh hSBg hCRe htwistedSpectral) IrreducibleAssembly.curveFrobeniusGenerating_holds).1 TotallyRealModularity.twBack (FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT hGA1) weightTwoIffInfinitesimalCharacter_holds mdlEx
end TotallyRealModularity.ResiduallyIrreducible
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.ResiduallyIrreducible
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.serreIrr : ResiduallyIrreducibleStatements.SerreIrr := (FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.serreIrr_of hGA1 hCoh hSBg hCRe htwistedSpectral) Q.kummerLocalCohomologyValuation_holds
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.serreIrrAny : ResiduallyIrreducibleStatements.SerreIrrAny := (FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.serreIrrAny_of hGA1 hCoh hSBg hCRe htwistedSpectral) Q.kummerLocalCohomologyValuation_holds
end TotallyRealModularity.ResiduallyIrreducible
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.EllipticConductor.ConductorExponentAssembly.ConductorExponentClosure
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.expAll_closed (h : Hilb) (q : Quot) : ExpAll :=
  ArtinEpsilonExponent.expAll_of h q (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) (FurtherClosedImplications.ModularityImplications.auxiliaryCompatibilityDatum hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) TotallyRealModularity.mulZ TotallyRealModularity.potentiallyGoodReduction_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ (FurtherClosedImplications.ModularityImplications.epsilonExponentSemistable_holds hGA1 hCoh hSBg) TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.upL_closed : UpL := prescribedLocalVectorsImplication_holds (TotallyRealModularity.toWeightTwoOfLowering_holds (ModusPonensForm.ConditionalTransfers.mainCoh hGA1) TotallyRealModularity.low)
end TotallyRealModularity.EllipticConductor.ConductorExponentAssembly.ConductorExponentClosure
namespace TotallyRealModularity.EllipticConductor
open ConductorExponentAssembly.ConductorExponentClosure
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond_of (h : Hilb) (q : Quot) : FunctionalEquationWithConductor :=
  condOf (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsA hGA1) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) TotallyRealModularity.cc TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.FirstModularityImplications.modE hGA1) ((FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.expAll_closed hGA1 hCoh hSBg) h q)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_of_quotient (h : Hilb) (q : Quot) (n : NewVectorExistsExponentOne) : SemistableModularityLevel :=
  semistableLevelImplication_holds (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsA hGA1) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) TotallyRealModularity.cc TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.FirstModularityImplications.modE hGA1) ((FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.expAll_closed hGA1 hCoh hSBg) h q) n (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.upL_closed hGA1)
    TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevel_of (h : Hilb) (q : Quot) (n : CasselmanNewVectorExists) : ModularityLevelEqConductor :=
  levelOf (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsA hGA1) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) TotallyRealModularity.cc TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.FirstModularityImplications.modE hGA1) ((FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.expAll_closed hGA1 hCoh hSBg) h q) n (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.upL_closed hGA1)
    TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond_ofH (h : Hilb) : FunctionalEquationWithConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond_of hGA1 hCoh hSBg) h (quotOf ramF)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_of (h : Hilb) (n : NewVectorExistsExponentOne) : SemistableModularityLevel := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_of_quotient hGA1 hCoh hSBg) h (quotOf ramF) n
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevel_ofH (h : Hilb) (n : CasselmanNewVectorExists) : ModularityLevelEqConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevel_of hGA1 hCoh hSBg) h (quotOf ramF) n
end TotallyRealModularity.EllipticConductor
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.EllipticConductor
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond : FunctionalEquationWithConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond_ofH hGA1 hCoh hSBg) hilb
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_holds₂ : SemistableModularityLevel :=
  (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_of hGA1 hCoh hSBg) hilb (newVectorExistsExponentOne_holds (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) epsF (artEpsOf epsF (quotOf ramF) (aIndOf ramF hilb)
    (chrOf epsF ramF (quotOf ramF) (aIndOf ramF hilb))) ramF)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevelNew (n : CasselmanNewVectorExists) : ModularityLevelEqConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevel_ofH hGA1 hCoh hSBg) hilb n
end TotallyRealModularity.EllipticConductor
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.CasselmanNewVector₂
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.Newvector.newV : EllipticConductor.CasselmanNewVectorExists := newVectorOfLocalNewVector_holds (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) EllipticConductor.epsF epsilonExponentArtinConductor_holds EllipticConductor.ramF localNewVector_holds
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.Newvector.mainLevel : ModularityLevelEqConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevelNew hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.Newvector.newV hGA1)
end TotallyRealModularity.CasselmanNewVector₂
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazur_and_compatibleSystems :
    (Main ∧ HasseWeilTotallyReal ∧ HasseWeilConductorAwaySix ∧ FunctionalEquationWithConductor ∧ ModularityLevelEqConductor ∧ SemistableModularityLevel ∧ SatoTateNonCMTotallyReal ∧ SerreCMCriterion ∧ RealJModularityCMField ∧ ReciprocalGenusTwoModularity) ∧
    (SerreBarAll ∧ SerreBarAny ∧ SerreBar ∧ SerreAny ∧ SerreAll ∧ ResiduallyIrreducible.ResiduallyIrreducibleStatements.SerreIrr ∧ ResiduallyIrreducible.ResiduallyIrreducibleStatements.SerreIrrAny ∧ SerreFiniteFlatAnyCharacter ∧ SerreFlat) ∧
    (G.FontaineMazurStatements.FontaineMazurGL2FiniteInertia₂ ∧ G.FontaineMazurStatements.FontaineMazurGL2FiniteInertia ∧ G.FontaineMazurStatements.FontaineMazurGL2LargePrime ∧ G.FontaineMazurStatements.FontaineMazurGL2AnyRamification ∧ (ResiduallyIrreducible.ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ ResiduallyIrreducible.ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime) ∧ G.FontaineMazurStatements.FontaineMazurParallelWeight ∧ G.FontaineMazurStatements.FontaineMazurAnyResidueField ∧ FontaineMazurOrdinaryAnyCharacter) ∧
    (ResiduallyIrreducible.ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular ∧ G.FontaineMazurStatements.CompatibleSystemModularityParallel ∧ OrdinaryCompatibleSystemModular) :=
  ⟨⟨(ClosedImplications.FirstModularityImplications.main hGA1 hCoh hSBg), (FurtherClosedImplications.ModularityImplications.mainZ hGA1 hCoh hSBg), (FurtherClosedImplications.ModularityImplications.hasseWeilConductorAwaySix_holds₂ hGA1 hCoh hSBg), (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond hGA1 hCoh hSBg), (FurtherClosedImplications.ModularityImplications.Newvector.mainLevel hGA1 hCoh hSBg), (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_holds₂ hGA1 hCoh hSBg), (ClosedImplications.FirstModularityImplications.satoTateCM hGA1 hCoh hSBg), cmCrit, (FurtherClosedImplications.ModularityImplications.realJAll hGA1 hCoh hSBg), (ClosedImplications.FirstModularityImplications.genus2 hGA1 hCoh hSBg)⟩,
    ⟨(FurtherClosedImplications.ModularityImplications.serreBarAll hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.serreBarAny hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.serreBar hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.serreAny hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.serreAll hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.serreIrr hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.serreIrrAny hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.serreFlatN hGA1 hCoh hSBg), (FurtherClosedImplications.ModularityImplications.serreFlat hGA1 hCoh hSBg)⟩,
    ⟨(FurtherClosedImplications.ModularityImplications.G.fontaineMazur_third_statement hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.G.fontaineMazur_finite_inertia_any_residue_field hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.G.fontaineMazur_fourth_statement hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.G.fontaineMazur_any_ramification_any_residue_field hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.fontaineMazur_residually_irreducible hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.G.fm hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.D.fontaineMazur_second_statement hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.fontaineMazurOrdN hGA1 hCoh hSBg)⟩, ⟨(FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.sysW hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.G.sys hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.ordinaryCompatibleSystemModular_holds₂ hGA1 hCoh hSBg)⟩⟩
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.LiftingStatements
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.LiftingStatements₂.automorphyLiftingRestated_holds : AutomorphyLiftingRestated.LiftG ∧ AutomorphyLiftingRestated.LiftB := automorphyLiftingRestated_of_lift (FurtherClosedImplications.LF.LiftingStatements₂.lift hGA1 hCRe htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.LiftingStatements₂.automorphyLiftingTheorems_holds : AutomorphyLiftingTheorems.LiftW ∧ AutomorphyLiftingTheorems.LiftM := automorphy_statement_transfer (FurtherClosedImplications.LF.LiftingStatements₂.lift2 hGA1 hCRe htwistedSpectral)
end AutomorphyLifting.LiftingStatements
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.Y
open AutomorphicTensorProduct.TensorProductFromCohomology
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.Y.iharaSystem_any_weight_with_level : IharaSystemAnyWeightWithLevel := iharaSystemAnyWeightWithLevel_of ((FurtherClosedImplications.LF.X.udX hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)) ((FurtherClosedImplications.LF.X.aut hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)) AutomorphyLifting.E.T.out0_holds ((FurtherClosedImplications.LF.X.g4S hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))
  _root_.TameTaylorWilesSystems.finIdx (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac _root_.TameTaylorWilesSystems.T.psi AutomorphyLifting.E.at' global_property_holds unitaryCuspSmallCentres_holds
  _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.ParahoricCharacters.blkIw lifting_auxiliary_first_holds
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.Y.firstLiftingUnipotentWithLevel_holds : FirstLiftingUnipotentWithLevel := firstLiftingUnipotentWithLevel_of AutomorphyLifting.X.patching_local_products (FurtherClosedImplications.LF.Y.iharaSystem_any_weight_with_level hGA1 hCRe htwistedSpectral) AutomorphyLifting.X.uni AutomorphyLifting.X.box (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim
  _root_.TameTaylorWilesSystems.chi _root_.TameTaylorWilesSystems.tameGal (FurtherClosedImplications.LF.E.gal0Main hGA1 hCRe htwistedSpectral) PerfectRingCohomology.dimLe
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.Y.harris_step_with_level : HarrisStepWithLevel := harrisStepWithLevel_of (FurtherClosedImplications.LF.Y.firstLiftingUnipotentWithLevel_holds hGA1 hCRe htwistedSpectral) ((FurtherClosedImplications.LF.X.exact_weights_odd_step hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)) AutomorphyLifting.X.hsb AutomorphyLifting.X.inW ((FurtherClosedImplications.LF.X.unW hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)) AutomorphyLifting.X.wtEx
  ((FurtherClosedImplications.LF.X.crystallineWeightBounds_holds₂ hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)) AutomorphyLifting.bf (FurtherClosedImplications.LF.E.gal0Main hGA1 hCRe htwistedSpectral) AutomorphyLifting.E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds AutomorphyLifting.X.tyt fieldConstructions_unconditional global_property_holds (unP_of lifting_first_hypotheses_hold AutomorphyLifting.E.at' lifting_auxiliary_third_holds)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.Y.monoXMain : ExactMonodromy := exactMonodromy_of_galoisRepresentationExists (FurtherClosedImplications.LF.Y.harris_step_with_level hGA1 hCRe htwistedSpectral) (parDom_of global_property_holds exponent_finite_place_holds) ((FurtherClosedImplications.LF.X.g4S hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)) (FurtherClosedImplications.LF.X.htWMain hGA1 hCRe htwistedSpectral)
  ((FurtherClosedImplications.LF.E.w2 hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))) ((FurtherClosedImplications.LF.X.raiseS hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)) ((FurtherClosedImplications.LF.X.crystallineWeightBounds_holds₂ hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)) (FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ hGA1) AutomorphyLifting.bf DworkFamily.T.grothendieckQuasiUnipotence_holds DworkFamily.T.ju _root_.TameTaylorWilesSystems.tameGal
  AutomorphyLifting.E.at' AutomorphyLifting.X.wtEx lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp (FurtherClosedImplications.LF.E.gal0Main hGA1 hCRe htwistedSpectral)
end AutomorphyLifting.Y
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
namespace LocalGlobalTotallyRealAssembly
variable {l : ℕ} [Fact l.Prime]
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.TotallyRealLocalGlobal.LocalGlobalTotallyRealAssembly.parameter_eq_shift {m : ℕ} (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal) :
    π.normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (m : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) :=
  (LocalCoefficients.Det.parOps (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) m (π.pt P hP) π.π).2.2.2.1
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.TotallyRealLocalGlobal.LocalGlobalTotallyRealAssembly.keyStep (uf : TrivialMonodromyPotentiallyUnramified) (rp : ResPt) (un : RegularAlgebraicSelfDualUnitary) (sp : UnramifiedCompatibilityTotallyReal) (ch : WeilDeligneTraceCharacter) {m : ℕ} (π : AutomorphicRepresentationsGL.FC m) (hm : m.Prime)
    (hπ : π.IsRegularAlgebraicSelfDual) {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)} (a : IsAttachedSemisimple π l ι r) (P : Ideal Zb) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (N : Fld) (fN : FiniteDimensional ℚ N) (gN : GalOver π.k N)
    (hN : ∀ y : Pt, y.P = (π.pt P hP).P → (π.pt P hP).k ≤ y.k → Ine (π.pt P hP).P ⊓ Gal y.k ≤ Gal N →
      SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt P hP) y 1 (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π)))
    {g : G} (hg : g ∈ (π.pt P hP).W) (hd : deg π.k P g < 0) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ ι (gen r g).val.trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) g ∧
      ∀ σ ∈ LocalInertiaGroup π.k P, σ ∈ Gal K → gen r σ = 1 := by
  haveI : IsTotallyReal π.k := hπ.1
  have hgi : g⁻¹ ∈ (π.pt P hP).W := inv_mem hg
  have hdeg : deg π.k P g⁻¹ = -deg π.k P g := deg_inv hg
  set d : ℕ := (deg π.k P g⁻¹).toNat with hd0
  have hdi : deg (π.pt P hP).k (π.pt P hP).P g⁻¹ = (d : ℤ) := by
    show deg π.k P g⁻¹ = _
    omega
  have dpos : 0 < d := by omega
  obtain ⟨gk, gc, -⟩ := TotallyRealModularity.TateModuleCompatibility.pos_deg hgi hdi
  obtain ⟨K, hkK, fK, trK, frK, -, iK⟩ := TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds π.k P g⁻¹ N d hP gk gc fN gN dpos
  haveI : NumberField K := { to_finiteDimensional := fK }
  haveI : IsTotallyReal K := trK
  obtain ⟨τK, raK, dK, w, res⟩ := (FurtherClosedImplications.FurtherAutomorphicImplications.automorphic_half_thmB0 hGA1) m π.k K hkK π.π hm hπ.2.1 hπ.2.2
  have u := un π.k m π.π hm.pos hπ.2.1 hπ.2.2
  obtain ⟨u', hres⟩ := res u
  have e1 := rp π.k K hkK m hm.pos π.π τK u u' hres P hP
  have hu : SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τK) := by
    rw [e1]; exact hN (ptP K inferInstance P hP) rfl hkK iK
  have attK : AutomorphyLifting.E.IsAttachedHalfExponent τK ι (AutomorphyLifting.E.hf m) r := (AutomorphyLifting.E.HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hm.pos a.1 τK hkK).1 ⟨hkK, hm.pos, w⟩
  have ssK : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff m l π.k K (gen r) fK hkK (AutomorphicRepresentationsGL.isRep_genericFibre a.1.1).1 a.2
  have wK := sp l m ι K τK r P hP hm.pos raK dK attK ssK hl hu
  have hT := (FurtherClosedImplications.LF.TotallyRealLocalGlobal.LocalGlobalTotallyRealAssembly.parameter_eq_shift hGA1) π P hP
  have wY : wdPar (ptP K inferInstance P hP) ι (fun g => (gen r g).val) =
      AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP) := by
    rw [wK, e1, hT, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.restrictParameter_shift]
  have hgy : g ∈ (ptP K inferInstance P hP).W := by
    have h1 : g⁻¹ ∈ (ptP K inferInstance P hP).W := Subgroup.subset_closure frK
    simpa using inv_mem h1
  have nonN : NoN (wdPar (ptP K inferInstance P hP) ι fun g => (gen r g).val) := by
    rw [wK]; exact (trivialMonodromy_shift_iff _ _).2 (trivialMonodromy_of_unramified hu)
  have repK : IsRep (Gal K) r := a.1.1.mono (Gal_anti hkK)
  have c1 := ch l m (ptP K inferInstance P hP) ι r repK hl nonN g hgy
  have ov : WeilDeligneTheory.Ov (π.pt P hP) (ptP K inferInstance P hP) 1 := ⟨hkK, one_mem _, by simp [ptP, AutomorphicRepresentationsGL.FC.pt, ptP]⟩
  refine ⟨K, fK, ?_, fun σ hσ hK => ?_⟩
  · rw [c1, wY, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over ov]
    simp [restrictConjCharacter, subgroupExtendByZero₃, hgy]
  · have U := (AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l m (ptP K inferInstance P hP) ι (gen r) hl
      ((AutomorphicRepresentationsGL.isRep_genericFibre repK).mono inf_le_right)).1 (by rw [wK]; exact AutomorphicRepresentationsGL.unr_shift.2 hu)
    exact U σ ⟨hσ.1, hK⟩
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.TotallyRealLocalGlobal.LocalGlobalTotallyRealAssembly.localGlobalTotallyReal_of (lo : LocalParameterFromTraces) (ch : WeilDeligneTraceCharacter) (uf : TrivialMonodromyPotentiallyUnramified) (rp : ResPt) (un : RegularAlgebraicSelfDualUnitary) (sp : UnramifiedCompatibilityTotallyReal) : LocalGlobalTrivialMonodromyTotallyReal := by
  intro m π l _ ι r hm hπ a P hP hl hN
  have hT := (FurtherClosedImplications.LF.TotallyRealLocalGlobal.LocalGlobalTotallyRealAssembly.parameter_eq_shift hGA1) π P hP
  have hN' : NoN (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) := by
    refine (trivialMonodromy_shift_iff ((1 - (m : ℝ)) / 2) _).1 ?_
    rw [← hT]; exact hN
  obtain ⟨N, fN, gN, hNy⟩ := uf (π.pt P hP) (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) hN'
  have dim : SymmetricPowerDeduction.Loc.parameterDim (π.normalizedTwistParameter P hP) = m := by
    rw [hT, TotallyRealModularity.TateModuleCompatibility.dimP_shift_eq]
    exact (LocalCoefficients.Det.parOps (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) m (π.pt P hP) π.π).2.2.2.2.1
  refine lo l m (π.pt P hP) ι r (π.normalizedTwistParameter P hP) a.1.1 hl dim hN
    (fun g hg hd => ((FurtherClosedImplications.LF.TotallyRealLocalGlobal.LocalGlobalTotallyRealAssembly.keyStep hGA1) uf rp un sp ch π hm hπ a P hP hl N fN gN hNy hg hd).choose_spec.2.1) ?_
  have ph := TotallyRealModularity.TateModuleCompatibility.weil'.phi (π.pt P hP)
  have hd : deg π.k P (Phi (π.pt P hP).k (π.pt P hP).P) < 0 := lt_of_eq_of_lt ph.2.1 (by norm_num)
  obtain ⟨K, fK, -, hK⟩ := (FurtherClosedImplications.LF.TotallyRealLocalGlobal.LocalGlobalTotallyRealAssembly.keyStep hGA1) uf rp un sp ch π hm hπ a P hP hl N fN gN hNy ph.1 hd
  exact ⟨K, fK, hK⟩
end LocalGlobalTotallyRealAssembly
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
