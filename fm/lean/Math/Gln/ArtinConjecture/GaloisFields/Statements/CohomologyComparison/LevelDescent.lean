import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.UniformLevel
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelLoweringOperators
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
def FiniteModelOfLevelDescent : Prop := LevDownM2 → FiniteModelHeckeGalois.NaturalFiniteModelGalois → FinModelHG
def FinLevN : Prop := LevDownM2 → UniformLevelHeckeOperators.FinLev
end ArtinGalois.Fam
