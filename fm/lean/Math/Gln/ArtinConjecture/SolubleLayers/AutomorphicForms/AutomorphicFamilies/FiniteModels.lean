import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.FiniteModelGalois
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.FiniteModelHecke
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LevelDescent
namespace ArtinSoluble.X.Fr

theorem FinModelHG_holds : ArtinGalois.Fam.FinModelHG := FinModelHG_of LevMatch_holds
theorem FinModelH_holds : ArtinGalois.Fam.FinModelH := FinModelH_of FinModelHG_holds

end ArtinSoluble.X.Fr
