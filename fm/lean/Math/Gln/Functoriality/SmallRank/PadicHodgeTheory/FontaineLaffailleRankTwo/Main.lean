import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.HilbertNinety
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryLiftDeterminant
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnitClasses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoDeterminant
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatReductionShapes
namespace TotallyRealModularity.FontaineLaffaille
theorem ordBox : OrdBox := (ordOf fun p _ => ⟨h1 p, rk2 p⟩).1
theorem localCrystallineLift_holds : KhareWintenbergerLifts.T.LocalCrystallineLift := (ordOf fun p _ => ⟨h1 p, rk2 p⟩).2
theorem flat : LocalCrystallineLiftSplit ∧ CrystallineReductionFlat := flatOf fun p _ => ⟨h1u p, rk2 p, triOf p (h1u p), ss p, u2 p⟩
theorem localCrystallineLiftSplit_holds : LocalCrystallineLiftSplit := flat.1
theorem boxFl : CrystallineReductionFlat := flat.2
end TotallyRealModularity.FontaineLaffaille
