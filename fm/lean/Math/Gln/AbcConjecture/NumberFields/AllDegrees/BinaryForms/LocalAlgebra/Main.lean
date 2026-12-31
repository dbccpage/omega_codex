import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.Assembly
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.BetaSide
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.PsiSide
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.BarRelationMembership
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.OneCopyFirstStage
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.FirstStage
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.LevelZero
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.SecondStage
import Gln.AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.PowerDegrees
import Gln.AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.ClassIsobaric

namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra

theorem oneCopyAlg : OneCopyAlg :=
  oneCopyAlg_of AbcNumberFields.BinaryForm.AlgebraAtPrime.classIsobaric betaSide psiSide barRelMem oneCopyFirst firstStage levelZeroOne
    secondStep secondDegrees

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
