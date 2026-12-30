import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.KummerDataHypothesesStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.AnalyticHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.FromIsometry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Main

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.KummerTowerAverages

theorem logDerivLimitTheoremOfKummerData_of (hUse : almostSurjectiveTraceAll) (hOO : axLemmaTowerLimitAll) (hAxF : axLemmaBaseFieldAll) :
    logDerivLimitTheoremOfKummerData := by
  intro p _ CC _ _ _ _ _ S ε r κ D h P f rf ka w hK hD hd
  exact logDerivLimitTheoremAnalytic_thm p CC S ε r κ D h P f rf ka w
    ⟨hK, hD,
      fun ε' r' κ' hK' => ⟨hOO p CC S ε' r' κ' hK', hUse p CC S ε' r' κ' hK'⟩,
      hAxF p CC S,
      kummerLogDerivApprox_thm p CC S⟩ hd

theorem logDerivLimitTheoremOfKummerData_of_isom (hI : rootFieldAutIsometric) (hOO : axLemmaTowerLimitAll) : logDerivLimitTheoremOfKummerData :=
  logDerivLimitTheoremOfKummerData_of
    (fun p _ CC _ _ _ _ _ S ε r κ hK => Use_of_Isom hI p CC S ε r κ hK)
    hOO
    (fun p _ CC _ _ _ _ _ S => axLemmaBaseField_holds S)

theorem logDerivLimitTheoremOfKummerData_thm : logDerivLimitTheoremOfKummerData :=
  logDerivLimitTheoremOfKummerData_of almostSurjectiveTraceAll_holds
    (fun p _ CC _ _ _ _ _ S ε r κ hK => axLemmaTowerLimit_of_isKummerData S ε r κ hK)
    (fun p _ CC _ _ _ _ _ S => axLemmaBaseField_holds S)

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
