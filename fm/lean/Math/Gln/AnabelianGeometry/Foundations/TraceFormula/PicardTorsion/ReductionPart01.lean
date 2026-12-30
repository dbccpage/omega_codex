import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.GluingStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Gluing
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.FromWeilPairing
import Gln.AnabelianGeometry.Foundations.Curves.KummerPairing.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericPlaceEvaluation.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.DivisorClassMain
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TorsionValueMain
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.PullbackDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PerfectnessCharZeroFiniteField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Main

namespace PadicSections
namespace G
namespace TraceFormulaReduction

open FrobeniusTraceConstantExtension

theorem traceFormulaModPrimePower_of_hilbertNinety_kummer (h3 : WeilPairingTraceIdentity) (h4c : ConstantPlacesFixed → HilbertNinetyTrivialization) (h5 : ConstantPlacesFixed → KummerElementValuation) :
    FrobeniusTraceFormula.TraceFormulaModPrimePower :=
  traceFormulaModPrimePower_of_gluing WeilPairingTraceFormula.end_holds translationDataOfWeilPairingConst_holds UnramifiedCoverNorm.t0_holds con2_holds h3 e_of_con2
    additiveTranslationCocycle_of_constantPlacesFixed weilPairingKummerIdentity_of_constantPlacesFixed h4c h5 PadicSections.K.ClPair_main
    (PadicSections.V.CPPerfG_main PadicSections.V.CBaseT_base PadicSections.K.ClPerf_main PadicSections.K.ClTorDivP_main PadicSections.K.moving_lemma_curve
      PadicSections.K.ClPair_main PadicSections.K.ClLev_main)
    CoverDegreePullback.degPull

end TraceFormulaReduction
end G
end PadicSections
