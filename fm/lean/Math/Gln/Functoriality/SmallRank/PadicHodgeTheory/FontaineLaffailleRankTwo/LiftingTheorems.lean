import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LiftingDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.PeriodMatrixCongruences
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.ResidualConstituent
section
namespace TotallyRealModularity.FontaineLaffaille
open RankTwoModularityLifting
theorem pass (h : RankTwoModularityLifting.In) : Pass := ⟨qDec, d1, d2 loc2 cnt, u1 loci, u2' QuaternionJacquetLanglands.U.quadraticCharacterUnramified_holds QuaternionJacquetLanglands.U.hil, u3 loci QuaternionJacquetLanglands.U.hil QuaternionJacquetLanglands.U.alg, u4,
  pick, cgOf, notE, BaseChangeAndInduction.Main.glob, TotallyRealModularity.cc, h.ji, h.gj, QuaternionJacquetLanglands.U.one, QuaternionJacquetLanglands.U.exQ⟩
theorem lcIn (h : RankTwoModularityLifting.In) : CrystallineLocalComponents.In := ⟨gal1 oneDimConstituent_heckeCharacter ch cnt, galois_of_localComponents loc2 gl2_generic_or_trivial_on_sl2, oneDimRestriction_characters, lCof, crisOf, BaseChangeAndInduction.Main.glob, QuaternionJacquetLanglands.U.exQ,
  QuaternionJacquetLanglands.U.uDat, QuaternionJacquetLanglands.U.uSoft, QuaternionJacquetLanglands.U.hil, QuaternionJacquetLanglands.U.uRes, QuaternionJacquetLanglands.U.one, qDec, h.basicHypotheses₂, h.nd, h.gal, h.cris⟩
end TotallyRealModularity.FontaineLaffaille
end
section
namespace TotallyRealModularity.FontaineLaffaille
theorem fontaineLaffaille_irreducible_unramified : FontaineLaffailleIrreducibleUnramified := fontaineLaffailleUnramOfInduction_holds fun p _ =>
  ⟨eps p, gr1 p, gr2 p (fontaineLaffaille_fullyFaithful p) (gr1 p), gr3 p (gr1 p), gradedInduction_holds p, fam p (gr1 p)⟩
theorem unramifiedLiftingFiniteness_holds : UnramifiedLiftingFiniteness := liftUOf (coreUOf fontaineLaffaille_irreducible_unramified)
theorem unramifiedLiftingStep_of_inputs (h : RankTwoModularityLifting.In) : UnramifiedLiftingStep := lift1Of unramifiedLiftingFiniteness_holds (uGalUOf (lcIn h)) (pass h)
theorem finitenessInCharacteristicL_of_inputs (h : RankTwoModularityLifting.In) : KhareWintenbergerLifts.T.FinitenessInCharacteristicL := finUOf unramifiedLiftingFiniteness_holds (uGalUOf (lcIn h)) (pass h)
end TotallyRealModularity.FontaineLaffaille
end
