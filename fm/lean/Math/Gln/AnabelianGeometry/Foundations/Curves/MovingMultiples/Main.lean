import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.GenericDeterminant

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem placeDivisorFourteenthStatement_of (hJc : PlaceDivisorTwelfthStatement) (hJ5 : J5) (hJ6 : J6) (hPv : PlaceDivisorSecondStatement) (hJ12 : JacobianTwelfthClause) (hAc : PlaceDivisorThirdStatement) (hJR : CurveWithFormFifthStatement)
    (hJ8 : J8) (hJ8L : J8L) : PlaceDivisorFourteenthStatement :=
  placeDivisorFourteenthStatement_of_reduction (genericValueMatrix_invertible genericValuesStatement_holds) hJc hJ5 hJ6 hPv hJ12 hAc hJR hJ8 hJ8L

end PadicSections.G.ThetaVarieties
