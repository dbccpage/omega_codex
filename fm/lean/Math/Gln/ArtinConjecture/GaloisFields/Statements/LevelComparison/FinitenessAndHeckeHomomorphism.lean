import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.IdentityHypotheses
set_option autoImplicit false
namespace ArtinGalois.Fam
def CohomologyFiniteLengthOfOperators : Prop := OpsIn2 → LevelCohomologyFiniteLength
def HeckeHomN : Prop := OpsIn2 → HeckeHom
def ResCorCommutesOfHeckeHom : Prop := OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → HeckeHom → ResCorCommutesSymmetric
def LocBridgeN : Prop := OpsIn2 → LevelCohomologyFiniteLength → HeckeHom → LocBridge
def IdPhiN : Prop := OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LevelCohomologyFiniteLength → HeckeHom → IdPhi
end ArtinGalois.Fam
