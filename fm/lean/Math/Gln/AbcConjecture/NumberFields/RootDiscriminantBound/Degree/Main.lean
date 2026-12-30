import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Degree.KorkineZolotarevReducedBasis
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Degree.Powers
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Degree.WideShear
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Degree.PlaneBasis
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Degree.OperatorLaws
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree
import Gln.AbcConjecture.NumberFields.AllDegrees.FieldExtension.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.KernelPrime

namespace AbcNumberFields.DegreeFree

theorem existsPlaneBasis : ExistsPlaneBasis :=
  existsPlaneBasisOf existsWideShear
    (reducedBasisOf existsKorkineZolotarev gramSchmidtUpper gramSchmidtLower unipotentReduction)

theorem existsSharpOver : ExistsSharpOver :=
  existsSharpOver_of existsPlaneBasis existsPower powerAct existsStablePart existsPartitionModelExtensionParty_holds normCharacter pairPrime
    wordLawsHold scalarIndexWords scalarIndexAll redLengthOf redLawsHold redSumOf powersOf operatorLawsOf sharpDegreeOf

end AbcNumberFields.DegreeFree
