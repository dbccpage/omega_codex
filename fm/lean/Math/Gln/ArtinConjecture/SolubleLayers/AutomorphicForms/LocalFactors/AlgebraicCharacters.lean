import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Weil
namespace ArtinSoluble.X.D10

theorem LamEx_holds : ArtinGalois.ZZ.LamEx := fun _ _ B _ K _ M _ _ le _ cm inv sum => Weil.exists_form (M := M) K le cm inv sum B.odd B.ι

end ArtinSoluble.X.D10
