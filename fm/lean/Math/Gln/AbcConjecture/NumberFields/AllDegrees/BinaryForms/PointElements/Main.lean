import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Assembly
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.CoveringRadiusBounds
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.LogNorm
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.ShiftBound
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.BalancedPoint
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.NearUnitBalanced
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.PartsBalanced
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.NearUnitSplit
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.SmallBezout
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.ScaledShearedPoint
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Existence
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.ElementErrorBounds
import Gln.AbcConjecture.NumberFields.BinaryForm.NumberField.PairHeight
import Gln.AbcConjecture.NumberFields.BinaryForm.NumberField.ShearChoice
import Gln.AbcConjecture.NumberFields.BinaryForm.NumberField.ShearAlgebra
import Gln.AbcConjecture.NumberFields.BinaryForm.NumberField.ShearCoefficients
import Gln.AbcConjecture.NumberFields.BinaryForm.NumberField.FormValueSize
import Gln.AbcConjecture.NumberFields.BinaryForm.NumberField.TruncatedRadical
import Gln.AbcConjecture.NumberFields.BinaryForm.NumberField.TruncatedRadicalScaling
import Gln.AbcConjecture.NumberFields.BinaryForm.NumberField.TruncatedRadicalShear
import Gln.AbcConjecture.NumberFields.FieldSide.FractionHeight
import Gln.AbcConjecture.NumberFields.FieldSide.PrimesByOrder

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open AbcNumberFields.DegreeFree

theorem formDataExists (hBE : BalancedElement) (hSR : SmallRemainder) : FormDataExists :=
  formDataExists_of (shiftLeError coverFacts)
    (rawDataExists coverFacts logNormLaws
      (pointStep (balancedPoint hBE (AbcNumberFields.BinaryForm.pairHeightOf AbcNumberFields.F.heightFraction) coverFacts) coverFacts
        AbcNumberFields.BinaryForm.shearChoice AbcNumberFields.BinaryForm.shearAlgebra AbcNumberFields.BinaryForm.shearCoeff
        AbcNumberFields.BinaryForm.formValueSize AbcNumberFields.BinaryForm.radicalTruncated AbcNumberFields.BinaryForm.truncatedScale
        (AbcNumberFields.BinaryForm.truncatedShearOf AbcNumberFields.BinaryForm.shearAlgebra))
      (nearUnitBalanced hBE coverFacts logNormLaws) (partsBalanced hBE AbcNumberFields.F.sorting coverFacts logNormLaws)
      (nearUnitSplit hSR coverFacts) (smallBezout hBE hSR coverFacts))
    (formDataOfRaw coverFacts logNormLaws)

end AbcNumberFields.DegreeFree.Form.Data
