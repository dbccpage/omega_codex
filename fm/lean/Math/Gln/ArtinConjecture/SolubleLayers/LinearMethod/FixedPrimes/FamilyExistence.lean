import Gln.ArtinConjecture.SolubleLayers.Main.AxisExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RepresentationExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.Reciprocity.Models
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamilyTheorems
namespace ArtinSoluble.L.Fix
open Main

theorem b2_exists {J : ArtinGalois.Fam.Base} (Δ : Main.Data J) : ArtinGalois.Data.CExists Δ.d9 ∧ ArtinGalois.Data.AxisExist Δ.d9 := ArtinSoluble.Main.b2_exists_holds Δ

end ArtinSoluble.L.Fix
