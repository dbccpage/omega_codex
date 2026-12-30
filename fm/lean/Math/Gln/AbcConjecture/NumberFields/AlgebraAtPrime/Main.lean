import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.Assembly
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.KoszulMembership
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.SizeBounds
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.BarredRelations
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.VariableSubstitution
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.FlatDivisibility
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.Shear
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.ShearSupport
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.KoszulAssembly
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.FlatDegree
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.CofactorUniqueness
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.FirstStage
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.LevelZero
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.InductionStep
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.ProductDegrees
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.MembershipChain
import Gln.AbcConjecture.NumberFields.AlgebraAtPrime.MonomialProduct

namespace AbcNumberFields.A

theorem algStage : AbcNumberFields.UniformInequality.AlgStage :=
  algStage_of sizeBounds barRelMem copyMapFacts flatDiv
    (koszulMem_of barRelMem shearMapFacts shearSupport koszulMemOfShearSupport_holds flatDiv flatDegree
      flatQuotUnique)
    firstStage levelZero stageStep stageFormDeg stageChain stageFormLast

end AbcNumberFields.A
