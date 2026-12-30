import Gln.ArtinConjecture.GaloisFields.Families.ModelReduction.Gluing
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FreeModel
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ArtinGalois.Fam
theorem fMModN2_holds : FiniteModelOfNaturalOperators := fun h1 h2 => ArtinGaloisProofs.NaturalFiniteModelGluing.glue h1 h2
end ArtinGalois.Fam
