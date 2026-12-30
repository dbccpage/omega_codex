import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.LatticeScaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.CuspConjugation

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W77
variable {p : ℕ} [Fact p.Prime]

theorem cuspCondition_of_inputs₂ (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI

end AbsoluteGrothendieck.CrossedProductExtension.W77
end
