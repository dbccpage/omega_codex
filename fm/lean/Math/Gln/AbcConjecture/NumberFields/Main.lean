import Gln.AbcConjecture.NumberFields.Foundations.UniformReduction
import Gln.AbcConjecture.NumberFields.LiouvilleRule.Main
import Gln.AbcConjecture.NumberFields.Calculus.Main
import Gln.AbcConjecture.NumberFields.IntegralCoordinates.Main
import Gln.AbcConjecture.NumberFields.FieldSide.Main
import Gln.AbcConjecture.NumberFields.UniformInequality.Assembly
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.Main

namespace AbcNumberFields

theorem uniform : AbcVojtaHyperbolicity.Uniform :=
  uniform_of machine BlockC.calcOf calcOOf_integralCoordDegreeBound F.fieldStage A.algStage UniformInequality.glue

end AbcNumberFields
