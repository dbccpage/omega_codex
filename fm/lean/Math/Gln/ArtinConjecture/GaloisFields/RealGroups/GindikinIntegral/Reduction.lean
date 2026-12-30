import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.FactorAtEmbedding
import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.UnitaryZariskiDense
import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.CoefficientAtIdentity
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit

theorem gindikinIntegral_of_highestWeightCoefficient (hI : IntOne) (hK : HermitianCoordJacobian) (hW : HighestWeightCoefficient) : ArtinGalois.Z.SchurLemmaGindikinIntegral :=
  gindikinIntegral_of_hermitianTangentDet hermitianTangentDet_holds (sig_of (sigMove_of congJac_holds)
    (sigOne_of hI commOne_holds schurU_holds (coefOne_of hK hW)))

end ArtinGaloisProofs.GindikinIntegralSplit
