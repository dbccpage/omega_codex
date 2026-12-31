import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Degree.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.ComonotoneBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.CoprimeIndex
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.DivisionMatrix
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.FibreReduction
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.FibreShape
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.MoveToZero
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.PrimeIdealDistribution
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.SharpLaws
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TorsionIncrement
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TowerIndex
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TwistedDivision
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TwistedEvaluation
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TwistedHeightSum
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TwistedSections
import Gln.AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.ValuesInTower

namespace AbcNumberFields.DegreeFree.Layer.Bounded

theorem existsSharpDegree_holds : ExistsSharpDegree :=
  existsSharpDegree_of_existsSharpOver existsSharpOver (sharpLawsOf twistedHeightSum twistedSections
    (twistedDivisionOf moveToZero divisionMatrix) (twistedEvaluationOf moveToZero) fibreShape
    (torsionGainOf towerIndex coprimeIndex valuesInTower shareIdeals comonotoneBound fibreShape) fibreReduction)

end AbcNumberFields.DegreeFree.Layer.Bounded
