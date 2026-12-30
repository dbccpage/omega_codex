import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.LatticeAlgebraicityScaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspConjugation

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W77
variable {p : ℕ} [Fact p.Prime]

theorem cuspCondition_of_inputs (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI

end AbsoluteGrothendieck.WeakMarkings.U.W77
end
