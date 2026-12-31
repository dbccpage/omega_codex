import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.ConditionalZetaIntegralTheorems
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.GeneralLinearSide
namespace UnitaryWhittaker
open UnitaryLift
theorem allEntireAndUnfolding_holds : AllEntireAndUnfolding := allEntireAndUnfolding_of_levi_fourier_measure tAdmL tBasic tLevi' UnitaryUnfolding.tFour UnfoldingIntegrals.tMeasN'
theorem gt_all : GlobalIngredients := gt allEntireAndUnfolding_holds
theorem endGlob_all : EndGlob := endGlob allEntireAndUnfolding_holds
theorem endEq_all (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) : EndEq := endEq allEntireAndUnfolding_holds l js
theorem unitaryZetaEquation_holds (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) : UnitaryConverseTheorem.UnitaryZetaEquation := unitaryZetaEquation_conditional allEntireAndUnfolding_holds l js
theorem tNV_all (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) : NonvanishingStatement := tNV allEntireAndUnfolding_holds l js
theorem zeta_integral_main_theorem_of_parts (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) (a : WhittakerVectorBoundAll) (b : UnfoldingIdentityOfBound) (c : ZetaIntegralConclusionOfUnfolding) : UnitaryConverseTheorem.UnitarySeriesHypotheses := zeta_integral_main_theorem_of_base base endGlob_all l js a b c
end UnitaryWhittaker
