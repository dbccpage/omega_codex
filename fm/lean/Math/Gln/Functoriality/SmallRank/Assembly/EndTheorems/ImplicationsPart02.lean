import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part05
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part06
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part08
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part09
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part10
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part12
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part14
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part15
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part16
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part17
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part18
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part19
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part20
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part21
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part22
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part24
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part25
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part28
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part29
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part30
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part31
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part32
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part33
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part34
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part35
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part36
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part37
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part38
namespace FurtherClosedImplications
theorem solubleAllOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary →
    _root_.SolubleTowers.BaseChange ∧ _root_.SolubleTowers.Towers ∧ _root_.SolubleTowers.Radical ∧ _root_.SolubleTowers.ArtinInside ∧ _root_.SolubleTowers.DedekindInside ∧ _root_.SolubleTowers.SerreSoluble ∧ _root_.SolubleTowers.NonNormal ∧ _root_.SolubleTowers.TensorAll ∧ _root_.SolubleTowers.MixedTransfers ∧ _root_.SolubleTowers.StrongInside ∧ _root_.SolubleTowers.TemperedAll :=
  FurtherClosedImplications.SO.all
theorem elliptic_modularity_theorems_of_galois_reps : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    (_root_.TotallyRealModularity.Main ∧ _root_.TotallyRealModularity.HasseWeilTotallyReal ∧ _root_.TotallyRealModularity.SatoTateNonCMTotallyReal ∧ _root_.TotallyRealModularity.SerreCMCriterion ∧ _root_.TotallyRealModularity.RealJModularityCMField ∧ _root_.TotallyRealModularity.ReciprocalGenusTwoModularity) ∧ (_root_.TotallyRealModularity.SerreAny ∧ _root_.TotallyRealModularity.SerreAll ∧ _root_.TotallyRealModularity.SerreFiniteFlatAnyCharacter ∧ _root_.TotallyRealModularity.SerreFlat) ∧ (_root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurParallelWeight ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurAnyResidueField ∧ _root_.TotallyRealModularity.FontaineMazurOrdinaryAnyCharacter ∧ _root_.TotallyRealModularity.FontaineMazurOrdinaryLevelPrimeToP) ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.CompatibleSystemModularityParallel ∧ _root_.TotallyRealModularity.OrdinaryCompatibleSystemModular :=
  FurtherClosedImplications.ModularityImplications.serre_fontaineMazur_compatibleSystems
theorem localGlobalCompat_of : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace →
    _root_.TotallyRealModularity.TateModuleLocalGlobalCompatibility :=
  FurtherClosedImplications.ModularityImplications.auxiliaryCompatibilityDatum
theorem elvFinalOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace →
    _root_.AbelianSurfaceModularity.Final :=
  FurtherClosedImplications.ModularInductionTensor.final
theorem abelianSurfaceEndomorphismCase_of_galoisRep : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace →
    _root_.AbelianSurfaceEndomorphismCase.Statement :=
  FurtherClosedImplications.ModularInductionTensor.finalB
theorem baseChange_GL2_of : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary →
    _root_.CyclicBaseChange.BaseChangeGL2FiniteExtension ∧ _root_.CyclicBaseChange.BaseChangeGL2CuspidalOfSymmetricPowers ∧ _root_.CyclicBaseChange.BaseChangeGLTwoTotallyReal :=
  FurtherClosedImplications.FurtherAutomorphicImplications.baseChange_gl_two_statements
theorem realJAnyOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace →
    _root_.CyclicBaseChange.TotallyRealJModularityAnyField :=
  FurtherClosedImplications.FurtherAutomorphicImplications.realJAny
theorem fromQOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace →
    _root_.CyclicBaseChange.RationalEllipticCurveModularityAnyField :=
  FurtherClosedImplications.FurtherAutomorphicImplications.fromQ
theorem fontaineMazur_of : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh →
    _root_.DworkFamily.St.FontaineMazurSystemsOddPrimeRank :=
  FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_statement_holds
theorem fontaineMazur_of_spectral : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.DworkFamily.St.FontaineMazurRegularWeights :=
  FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurRegular_statement_holds
theorem fmcFinalOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.DworkFamily.FontaineMazurPrimeRank₂ :=
  FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurConsecutive_holds
theorem fontaineMazur_compatibleSystem_of_spectral : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.DworkFamily.X.FontaineMazurSystemOddPrimeRank :=
  FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_compatible_system₂
theorem galoisRep_attached_of : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.UnitaryTraceFormula.GalWeak ∧ _root_.ConjSelfDualGaloisRep.GalWeak ∧ _root_.UnitaryTraceFormula.GaloisRepSelfDualTotallyReal ∧ _root_.UnitaryTraceFormula.GaloisRepPolarisableTotallyReal ∧ _root_.UnitaryTraceFormula.GaloisRepPolarisableCM ∧ _root_.UnitaryTraceFormula.Rational ∧ _root_.UnitaryTraceFormula.UnitaryFundamentalLemma ∧ _root_.UnitaryTraceFormula.UnitOrbitalIntegralBasics :=
  FurtherClosedImplications.GaloisRepImplications.main
theorem liftOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.AutomorphyLifting.LiftingStatements.Lift :=
  FurtherClosedImplications.LF.LiftingStatements₂.lift
theorem lift2Of : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.AutomorphyLifting.LiftingStatements.AutomorphyLiftingWeightAndMonodromy :=
  FurtherClosedImplications.LF.LiftingStatements₂.lift2
theorem thmBOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.AutomorphyLifting.X.SemisimpleAttachedRepresentations :=
  FurtherClosedImplications.LF.X.thmBMain
theorem crystallinity_of_spectral : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.Crystallinity.CrW :=
  FurtherClosedImplications.Crystallinity₂.crW
theorem elliptic_modularity_theorems_conductor_of_galois_reps : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    (_root_.TotallyRealModularity.Main ∧ _root_.TotallyRealModularity.HasseWeilTotallyReal ∧ _root_.TotallyRealModularity.HasseWeilConductorAwaySix ∧ _root_.TotallyRealModularity.FunctionalEquationWithConductor ∧ _root_.TotallyRealModularity.ModularityLevelEqConductor ∧ _root_.TotallyRealModularity.SemistableModularityLevel ∧ _root_.TotallyRealModularity.SatoTateNonCMTotallyReal ∧ _root_.TotallyRealModularity.SerreCMCriterion ∧ _root_.TotallyRealModularity.RealJModularityCMField ∧ _root_.TotallyRealModularity.ReciprocalGenusTwoModularity) ∧ (_root_.TotallyRealModularity.SerreBarAll ∧ _root_.TotallyRealModularity.SerreBarAny ∧ _root_.TotallyRealModularity.SerreBar ∧ _root_.TotallyRealModularity.SerreAny ∧ _root_.TotallyRealModularity.SerreAll ∧ _root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.SerreIrr ∧ _root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.SerreIrrAny ∧ _root_.TotallyRealModularity.SerreFiniteFlatAnyCharacter ∧ _root_.TotallyRealModularity.SerreFlat) ∧ (_root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurGL2FiniteInertia₂ ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurGL2FiniteInertia ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurGL2LargePrime ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurGL2AnyRamification ∧ (_root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ _root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime) ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurParallelWeight ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurAnyResidueField ∧ _root_.TotallyRealModularity.FontaineMazurOrdinaryAnyCharacter) ∧ _root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.CompatibleSystemModularityParallel ∧ _root_.TotallyRealModularity.OrdinaryCompatibleSystemModular :=
  FurtherClosedImplications.ModularityImplications.fontaineMazur_and_compatibleSystems
theorem allStatementsOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.DworkFamily.St.FontaineMazurRegularWeights ∧ _root_.DworkFamily.St.FontaineMazurConsecutiveWeights ∧ _root_.DworkFamily.St.FontaineMazurOddRankAtLeastThree ∧ _root_.DworkFamily.St.FontaineMazurOddRankSqDegree ∧ _root_.DworkFamily.St.FontaineMazurOddPrimeRankResIrred ∧ _root_.DworkFamily.St.FontaineMazurOddRankResIrred ∧ _root_.DworkFamily.St.FontaineMazurConsecutiveResIrred ∧ _root_.DworkFamily.St.FontaineMazurCompatibleSystem ∧ _root_.DworkFamily.St.FontaineMazurTotallyRealResIrred ∧ _root_.DworkFamily.St.FontaineMazurOddSmallPrime ∧ _root_.DworkFamily.St.FontaineMazurOddRankAdequate :=
  FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurTheorems.allStatements
theorem allRanksOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.DworkFamily.DiscHyp → _root_.DworkFamily.St.FontaineMazurRankGeThreeResIrred ∧ _root_.DworkFamily.St.FontaineMazurAllRankSqDegree :=
  FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurTheorems.allRanks
theorem automorphyLifting_of_galoisRepAtSplitPlaces : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.AutomorphyLiftingRestated.LiftG ∧ _root_.AutomorphyLiftingRestated.LiftB :=
  FurtherClosedImplications.LF.LiftingStatements₂.automorphyLiftingRestated_holds
theorem modularityLifting_pair_of : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.AutomorphyLiftingTheorems.LiftW ∧ _root_.AutomorphyLiftingTheorems.LiftM :=
  FurtherClosedImplications.LF.LiftingStatements₂.automorphyLiftingTheorems_holds
theorem anyWeightLiftingIrreducible_of_spectral : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.AutomorphyLifting.Q.AnyWeightLiftingIrreducible :=
  FurtherClosedImplications.LF.Q.anyWeightLiftingIrreducible_holds
theorem monodromyLiftingIrreducible_of_spectral : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.AutomorphyLifting.Q.MonodromyLiftingIrreducible :=
  FurtherClosedImplications.LF.Q.monodromyLiftingIrreducible_holds
theorem localGlobalCompat_totallyReal_of : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.AutomorphyLifting.TrivialMonodromyCompatibility.LocalGlobalTrivialMonodromyTotallyReal :=
  FurtherClosedImplications.LF.TotallyRealLocalGlobal.localGlobalTotallyReal_holds₂
theorem monoXOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField →
    _root_.AutomorphyLifting.Y.ExactMonodromy :=
  FurtherClosedImplications.LF.Y.monoXMain
theorem vaEndsOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField → _root_.MiddleDegreeVanishing.Van →
    _root_.ModularityOverCMFields.Ends :=
  FurtherClosedImplications.PotentialModularityResults.endsOfVan
theorem vaMainOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField → _root_.MiddleDegreeVanishing.Van →
    _root_.ModularityOverCMFields.Main :=
  fun a b c d e f => (FurtherClosedImplications.PotentialModularityResults.endsOfVan a b c d e f).main
theorem vaMainEndOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField → _root_.MiddleDegreeVanishing.Van →
    _root_.ModularityOverCMFields.ModularityOverCMViaEndomorphismRing :=
  fun a b c d e f => (FurtherClosedImplications.PotentialModularityResults.endsOfVan a b c d e f).mainEnd
theorem fontaineMazur_of_vanishing_of : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField → _root_.MiddleDegreeVanishing.Van →
    _root_.ModularityOverCMFields.WithoutGenericity.FontaineMazurCrystallineCMSplit :=
  fun a b c d e f => (FurtherClosedImplications.PotentialModularityResults.endsOfVan a b c d e f).fm
theorem ellipticCurvesCMOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField → _root_.MiddleDegreeVanishing.Van →
    _root_.ModularityOverCMFields.Main ∧ _root_.ModularityOverCMFields.ModularityOverCMViaEndomorphismRing :=
  fun a b c d e f => ⟨(FurtherClosedImplications.PotentialModularityResults.endsOfVan a b c d e f).main, (FurtherClosedImplications.PotentialModularityResults.endsOfVan a b c d e f).mainEnd⟩
theorem systemsCMOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.Crystallinity.GaloisRepAtSplitPlaces → _root_.TwistedTraceFormula.TwistedTraceIdentityCMField → _root_.MiddleDegreeVanishing.Van →
    _root_.DerivedPatching.CompatibleSystemModularity.SysAll :=
  fun a b c d e f => _root_.DerivedPatching.sysAllOf (FurtherClosedImplications.PotentialModularityResults.endsOfVan a b c d e f).fm
theorem solubleAll : _root_.SolubleTowers.BaseChange ∧ _root_.SolubleTowers.Towers ∧ _root_.SolubleTowers.Radical ∧ _root_.SolubleTowers.ArtinInside ∧ _root_.SolubleTowers.DedekindInside ∧ _root_.SolubleTowers.SerreSoluble ∧ _root_.SolubleTowers.NonNormal ∧ _root_.SolubleTowers.TensorAll ∧ _root_.SolubleTowers.MixedTransfers ∧ _root_.SolubleTowers.StrongInside ∧ _root_.SolubleTowers.TemperedAll :=
  solubleAllOf ModusPonensForm.ga1
theorem elliptic_modularity_theorems : (_root_.TotallyRealModularity.Main ∧ _root_.TotallyRealModularity.HasseWeilTotallyReal ∧ _root_.TotallyRealModularity.SatoTateNonCMTotallyReal ∧ _root_.TotallyRealModularity.SerreCMCriterion ∧ _root_.TotallyRealModularity.RealJModularityCMField ∧ _root_.TotallyRealModularity.ReciprocalGenusTwoModularity) ∧ (_root_.TotallyRealModularity.SerreAny ∧ _root_.TotallyRealModularity.SerreAll ∧ _root_.TotallyRealModularity.SerreFiniteFlatAnyCharacter ∧ _root_.TotallyRealModularity.SerreFlat) ∧ (_root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurParallelWeight ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurAnyResidueField ∧ _root_.TotallyRealModularity.FontaineMazurOrdinaryAnyCharacter ∧ _root_.TotallyRealModularity.FontaineMazurOrdinaryLevelPrimeToP) ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.CompatibleSystemModularityParallel ∧ _root_.TotallyRealModularity.OrdinaryCompatibleSystemModular :=
  elliptic_modularity_theorems_of_galois_reps ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem localGlobalCompat : _root_.TotallyRealModularity.TateModuleLocalGlobalCompatibility :=
  localGlobalCompat_of ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem elvFinal : _root_.AbelianSurfaceModularity.Final :=
  elvFinalOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem elvFinalB : _root_.AbelianSurfaceEndomorphismCase.Statement :=
  abelianSurfaceEndomorphismCase_of_galoisRep ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem baseChange_GL2 : _root_.CyclicBaseChange.BaseChangeGL2FiniteExtension ∧ _root_.CyclicBaseChange.BaseChangeGL2CuspidalOfSymmetricPowers ∧ _root_.CyclicBaseChange.BaseChangeGLTwoTotallyReal :=
  baseChange_GL2_of ModusPonensForm.ga1
theorem realJAny : _root_.CyclicBaseChange.TotallyRealJModularityAnyField :=
  realJAnyOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem fromQ : _root_.CyclicBaseChange.RationalEllipticCurveModularityAnyField :=
  fromQOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem fontaineMazur_holds : _root_.DworkFamily.St.FontaineMazurSystemsOddPrimeRank :=
  fontaineMazur_of ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh
theorem fontaineMazurW_holds : _root_.DworkFamily.St.FontaineMazurRegularWeights :=
  fontaineMazur_of_spectral ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem fontaineMazurC_holds : _root_.DworkFamily.FontaineMazurPrimeRank₂ :=
  fmcFinalOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem fontaineMazur_compatible_system₂ : _root_.DworkFamily.X.FontaineMazurSystemOddPrimeRank :=
  fontaineMazur_compatibleSystem_of_spectral ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem galoisRep_attached : _root_.UnitaryTraceFormula.GalWeak ∧ _root_.ConjSelfDualGaloisRep.GalWeak ∧ _root_.UnitaryTraceFormula.GaloisRepSelfDualTotallyReal ∧ _root_.UnitaryTraceFormula.GaloisRepPolarisableTotallyReal ∧ _root_.UnitaryTraceFormula.GaloisRepPolarisableCM ∧ _root_.UnitaryTraceFormula.Rational ∧ _root_.UnitaryTraceFormula.UnitaryFundamentalLemma ∧ _root_.UnitaryTraceFormula.UnitOrbitalIntegralBasics :=
  galoisRep_attached_of ModusPonensForm.ga1 _root_.TwistedTraceFormula.spec
theorem lift : _root_.AutomorphyLifting.LiftingStatements.Lift :=
  liftOf ModusPonensForm.ga1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem lift2 : _root_.AutomorphyLifting.LiftingStatements.AutomorphyLiftingWeightAndMonodromy :=
  lift2Of ModusPonensForm.ga1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem thmB : _root_.AutomorphyLifting.X.SemisimpleAttachedRepresentations :=
  thmBOf ModusPonensForm.ga1 _root_.TwistedTraceFormula.spec
theorem crW : _root_.Crystallinity.CrW :=
  crystallinity_of_spectral ModusPonensForm.ga1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem elliptic_modularity_theorems_conductor : (_root_.TotallyRealModularity.Main ∧ _root_.TotallyRealModularity.HasseWeilTotallyReal ∧ _root_.TotallyRealModularity.HasseWeilConductorAwaySix ∧ _root_.TotallyRealModularity.FunctionalEquationWithConductor ∧ _root_.TotallyRealModularity.ModularityLevelEqConductor ∧ _root_.TotallyRealModularity.SemistableModularityLevel ∧ _root_.TotallyRealModularity.SatoTateNonCMTotallyReal ∧ _root_.TotallyRealModularity.SerreCMCriterion ∧ _root_.TotallyRealModularity.RealJModularityCMField ∧ _root_.TotallyRealModularity.ReciprocalGenusTwoModularity) ∧ (_root_.TotallyRealModularity.SerreBarAll ∧ _root_.TotallyRealModularity.SerreBarAny ∧ _root_.TotallyRealModularity.SerreBar ∧ _root_.TotallyRealModularity.SerreAny ∧ _root_.TotallyRealModularity.SerreAll ∧ _root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.SerreIrr ∧ _root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.SerreIrrAny ∧ _root_.TotallyRealModularity.SerreFiniteFlatAnyCharacter ∧ _root_.TotallyRealModularity.SerreFlat) ∧ (_root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurGL2FiniteInertia₂ ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurGL2FiniteInertia ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurGL2LargePrime ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurGL2AnyRamification ∧ (_root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ _root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime) ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurParallelWeight ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.FontaineMazurAnyResidueField ∧ _root_.TotallyRealModularity.FontaineMazurOrdinaryAnyCharacter) ∧ _root_.TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular ∧ _root_.TotallyRealModularity.G.FontaineMazurStatements.CompatibleSystemModularityParallel ∧ _root_.TotallyRealModularity.OrdinaryCompatibleSystemModular :=
  elliptic_modularity_theorems_conductor_of_galois_reps ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem allStatements : _root_.DworkFamily.St.FontaineMazurRegularWeights ∧ _root_.DworkFamily.St.FontaineMazurConsecutiveWeights ∧ _root_.DworkFamily.St.FontaineMazurOddRankAtLeastThree ∧ _root_.DworkFamily.St.FontaineMazurOddRankSqDegree ∧ _root_.DworkFamily.St.FontaineMazurOddPrimeRankResIrred ∧ _root_.DworkFamily.St.FontaineMazurOddRankResIrred ∧ _root_.DworkFamily.St.FontaineMazurConsecutiveResIrred ∧ _root_.DworkFamily.St.FontaineMazurCompatibleSystem ∧ _root_.DworkFamily.St.FontaineMazurTotallyRealResIrred ∧ _root_.DworkFamily.St.FontaineMazurOddSmallPrime ∧ _root_.DworkFamily.St.FontaineMazurOddRankAdequate :=
  allStatementsOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem allRanks : _root_.DworkFamily.DiscHyp → _root_.DworkFamily.St.FontaineMazurRankGeThreeResIrred ∧ _root_.DworkFamily.St.FontaineMazurAllRankSqDegree :=
  allRanksOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem liftG_and_liftB_holds : _root_.AutomorphyLiftingRestated.LiftG ∧ _root_.AutomorphyLiftingRestated.LiftB :=
  automorphyLifting_of_galoisRepAtSplitPlaces ModusPonensForm.ga1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem liftW_and_liftM_holds : _root_.AutomorphyLiftingTheorems.LiftW ∧ _root_.AutomorphyLiftingTheorems.LiftM :=
  modularityLifting_pair_of ModusPonensForm.ga1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem anyWeightLiftingIrreducible_holds₂ : _root_.AutomorphyLifting.Q.AnyWeightLiftingIrreducible :=
  anyWeightLiftingIrreducible_of_spectral ModusPonensForm.ga1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem monodromyLiftingIrreducible_holds₂ : _root_.AutomorphyLifting.Q.MonodromyLiftingIrreducible :=
  monodromyLiftingIrreducible_of_spectral ModusPonensForm.ga1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem localGlobalTotallyReal_holds₃ : _root_.AutomorphyLifting.TrivialMonodromyCompatibility.LocalGlobalTrivialMonodromyTotallyReal :=
  localGlobalCompat_totallyReal_of ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.TwistedTraceFormula.spec
theorem monoX : _root_.AutomorphyLifting.Y.ExactMonodromy :=
  monoXOf ModusPonensForm.ga1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec
theorem vaEnds : _root_.ModularityOverCMFields.Ends :=
  vaEndsOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec _root_.ModularityOverCMFields.Final.van
theorem vaMain : _root_.ModularityOverCMFields.Main :=
  vaMainOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec _root_.ModularityOverCMFields.Final.van
theorem vaMainEnd : _root_.ModularityOverCMFields.ModularityOverCMViaEndomorphismRing :=
  vaMainEndOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec _root_.ModularityOverCMFields.Final.van
theorem fontaineMazur_variant_holds : _root_.ModularityOverCMFields.WithoutGenericity.FontaineMazurCrystallineCMSplit :=
  fontaineMazur_of_vanishing_of ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec _root_.ModularityOverCMFields.Final.van
theorem ellipticCurvesCM : _root_.ModularityOverCMFields.Main ∧ _root_.ModularityOverCMFields.ModularityOverCMViaEndomorphismRing :=
  ellipticCurvesCMOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec _root_.ModularityOverCMFields.Final.van
theorem systemsCM : _root_.DerivedPatching.CompatibleSystemModularity.SysAll :=
  systemsCMOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1 _root_.Crystallinity.ga1 _root_.TwistedTraceFormula.spec _root_.ModularityOverCMFields.Final.van
end FurtherClosedImplications
