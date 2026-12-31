import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.CuspConjugation

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W77
variable {p : ℕ} [Fact p.Prime]

theorem cuspCondition_of_inputs₂_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p :=
  Tw.tw_Cusp_atEveryPrime hI

end AbsoluteGrothendieck.CrossedProductExtension.W77

end
