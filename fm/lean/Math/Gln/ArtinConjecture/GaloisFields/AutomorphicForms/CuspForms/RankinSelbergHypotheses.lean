import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.RankinSelbergHypotheses
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.Functoriality.SmallRank.LFunctions.Asai.PoleTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.Main
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.AveragedIdentity
import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.DefiniteUnitaryGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.SymplecticMatrixDatum
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor
set_option autoImplicit false
namespace ArtinGalois.CuspFormRankinSelbergHypotheses
theorem rankinSelbergHypotheses_holds : RankinSelbergHypotheses := ⟨RankinSelbergTheory.Main.js, RankinSelbergTheory.Main.part, RankinSelbergTheory.Main.ent, RankinSelbergTheory.Main.fe, ArchimedeanWhittakerTheory.mbX, RankinSelbergTheory.Main.ms, RankinSelbergTheory.Main.h2, BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂,
  CyclicBaseChange.A.splitStrongMultiplicityOne_of_split (SolubleTowers.splitC CyclicBaseChange.Top.inn), CyclicBaseChange.Top.topC, CyclicBaseChange.ramanujanBoundAE_of_inputs CyclicBaseChange.Top.inn CyclicBaseChange.Top.delT CyclicBaseChange.Top.exE, CyclicBaseChange.boundU', CyclicBaseChange.boundInf2',
  CyclicBaseChange.ramanujanTemperedOfSquareIntegrableCoefficient_holds, BaseChangeAndInduction.Main.glob, BaseChangeAndInduction.Main.exponentBounds_holds, LocalLanglandsCorrespondence.uniP_of_in CyclicBaseChange.Top.inn, LocalLanglandsCorrespondence.exP, BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds, BaseChangeAndInduction.divLoc, BaseChangeAndInduction.Main.locN, BaseChangeAndInduction.Main.supercuspidalGlobalisation_holds₃⟩
theorem epsilonExponentArtinConductor_holds₃ : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor := TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds
theorem loc : Loc := ⟨LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal, LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂, CyclicBaseChange.L.ls, CyclicBaseChange.L.lp, LocalHarmonicAnalysis.StrongMultiplicityOne₂.du LocalHarmonicAnalysis.StrongMultiplicityOne₂.uq, epsilonExponentArtinConductor_holds₃⟩
theorem fl : FlickerConverseHypotheses := ⟨CMBaseChange.asaiUnfolding_of_averagedFourierExpansion CMBaseChange.cmp CMBaseChange.conj CMBaseChange.step (CMBaseChange.averagedFourierExpansion_of CMBaseChange.cmp CMBaseChange.conj) (CMBaseChange.intZ_of_cmp_of_conj CMBaseChange.cmp CMBaseChange.conj), CMBaseChange.locU CMBaseChange.lit,
  CMBaseChange.asaiLocalIntegralAnyPlace_holds CMBaseChange.cmp, RankinSelbergTheory.ArchimedeanIwasawa.arch CMBaseChange.cmp, CyclicBaseChange.A.dominatedFamilyContinuation_holds, CyclicBaseChange.A.globP CyclicBaseChange.A.dominatedFamilyContinuation_holds, CyclicBaseChange.A.dist CyclicBaseChange.A.hkE, UnitaryConverseTheorem.tSpec, CellEstimates.ExpPolynomialsAndLatticeHeights.lemma53⟩
theorem tr : Tr := ⟨CyclicBaseChange.baseChangeC, CyclicBaseChange.inductionQ, CyclicBaseChange.Top.o3.x16, CyclicBaseChange.C.pQ⟩
theorem un : DefiniteUnitaryHypotheses := ⟨UnitaryBaseChange.inp BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob, UnitaryBaseChange.abstract_ascent, UnitaryBaseChange.abstract_descent,
  UnitaryBaseChange.hp' BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 (SimpleTraceFormula.globalJacquetLanglandsTransfer_of BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob), UnitaryBaseChange.gd', UnitaryBaseChange.ida,
  UnitaryBaseChange.count UnitaryBaseChange.soft, UnitaryBaseChange.landM, UnitaryBaseChange.ClozelConjugateForm.definiteFrameExists₂, UnitaryBaseChange.UClSd.seed0 UnitaryBaseChange.soft UnitaryBaseChange.loc⟩
theorem dic : Dic := ⟨RamanujanSelberg.isoB, RamanujanSelberg.isoC, RamanujanSelberg.isoD, RamanujanSelberg.infE, RamanujanSelberg.cuspFormPairsWithCuspidal_holds, RamanujanSelberg.spec2, RamanujanSelberg.bdd, RamanujanSelberg.hkL, RamanujanSelberg.satakeLocalComponentProperties_holds, RamanujanSelberg.linkedFormLocalComparison_holds, RamanujanSelberg.upV, RamanujanSelberg.upH⟩
theorem all : All := ⟨rankinSelbergHypotheses_holds, loc, fl, tr, un, dic⟩
end ArtinGalois.CuspFormRankinSelbergHypotheses
