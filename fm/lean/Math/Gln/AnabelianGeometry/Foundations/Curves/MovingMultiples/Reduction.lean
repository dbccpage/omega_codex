import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.ClosedBaseField
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.GenericClause
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.SpecializationClause
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.Part01
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.Part02
import Gln.AnabelianGeometry.Foundations.Valuations.FieldSpecialization.FiniteOnSet
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem placeDivisorFourteenthStatement_of_reduction (hFg : GenericValueMatrixInvertible) (hJc : PlaceDivisorTwelfthStatement) (hJ5 : J5) (hJ6 : J6) (hPv : PlaceDivisorSecondStatement) (hJ12 : JacobianTwelfthClause)
    (hAc : PlaceDivisorThirdStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) : PlaceDivisorFourteenthStatement :=
  placeDivisorFourteenthStatement_of_clauses (existsClosedFieldOfClasses_of_J5 hJ5) (movingMultiplesClause_of_clauses hJ5 hJ6 hJ12 hAc)
    (genericTupleSpecializesNonspecial_of exists_function_pole_only_at_infinity nonspecial_of_valueMatrix_invertible hFg (genericValues_algebraicIndependent genericValuesStatement_holds) (rationalPoint_of_rationalValue genericValuesStatement_holds hPv) placeDivisorThirteenthStatement_holds
      hJR hJ8 hJ8L hPv) hJc hJ5 hJ6 hPv

end PadicSections.G.ThetaVarieties
