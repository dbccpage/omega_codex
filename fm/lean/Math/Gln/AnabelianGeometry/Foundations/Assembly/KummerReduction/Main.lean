import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.FromHypotheses
import Gln.AnabelianGeometry.Foundations.LFunctions.ModEllCongruence.Main
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.Main
import Gln.AnabelianGeometry.Foundations.Assembly.WordOperators.TargetExistence
import Gln.AnabelianGeometry.Foundations.Assembly.WordOperators.CornerMonoidTheorem
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.FromDigitWordLemma

namespace PadicSections

theorem h0_holds : G.FiniteFieldElementStatement :=
  G.h0_of_open G.LPolynomialComparison.reductionHypothesisOfKummer_holds (G.ModelFactsAllLevels.modelsAfterBaseChange'_of_lemK G.Hzk.LemK2_holds) G.Hzk.TgtEx_holds
    G.WittIntegralReciprocalRoots.coreM_holds

end PadicSections
