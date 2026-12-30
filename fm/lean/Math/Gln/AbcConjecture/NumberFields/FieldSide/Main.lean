import Gln.AbcConjecture.NumberFields.FieldSide.Assembly
import Gln.AbcConjecture.NumberFields.FieldSide.HouseCalculus
import Gln.AbcConjecture.NumberFields.FieldSide.MinkowskiIdealLattice
import Gln.AbcConjecture.NumberFields.FieldSide.FractionHeight
import Gln.AbcConjecture.NumberFields.FieldSide.RadicalBound
import Gln.AbcConjecture.NumberFields.FieldSide.PrimesByOrder
import Gln.AbcConjecture.NumberFields.FieldSide.Bezout
import Gln.AbcConjecture.NumberFields.FieldSide.HeightLaws
import Gln.AbcConjecture.NumberFields.FieldSide.PsiRadical
import Gln.AbcConjecture.NumberFields.FieldSide.PsiComplex
import Gln.AbcConjecture.NumberFields.FieldSide.LetterRelations
import Gln.AbcConjecture.NumberFields.FieldSide.PsiHeight
import Gln.AbcConjecture.NumberFields.FieldSide.BoundedHouseOrbit
import Gln.AbcConjecture.NumberFields.FieldSide.Representative
import Gln.AbcConjecture.NumberFields.FieldSide.PrimeClassSplitting
import Gln.AbcConjecture.NumberFields.FieldSide.ApproximateUnit
import Gln.AbcConjecture.NumberFields.FieldSide.LetterElementsExist
import Gln.AbcConjecture.NumberFields.FieldSide.LetterUpperBound
import Gln.AbcConjecture.NumberFields.FieldSide.LetterLowerBound

namespace AbcNumberFields.F

theorem fieldStage : AbcNumberFields.UniformInequality.FieldStage fieldStageConst :=
  fieldStage_of houseCalculus minkowskiUpper heightFraction radicalBound sorting bezout heightLaws psiRadical psiComplex letterRelations psiHeightOf boundedOf
    representativeOf splitOf nearUnitOf rawOf letterUpperOf letterLowerOf

end AbcNumberFields.F
