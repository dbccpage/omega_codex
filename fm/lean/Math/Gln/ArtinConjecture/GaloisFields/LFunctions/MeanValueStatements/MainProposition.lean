import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.MonomialIntegralShift
set_option autoImplicit false
namespace ArtinGalois.MonomialIntegralShift
def FlatAsm : Prop := SelectionFamilyTruncation.WeightFamilyLengthBound → SelectionFamilyTruncation.TotalWeightIntegralIdentity → MonomialIntegralLineShift → Low → CoefficientwiseIntegralClaims.FlatRepN
def Final : Prop := HankelTransformContinuation.PairContinuationOfOftenGood
end ArtinGalois.MonomialIntegralShift
