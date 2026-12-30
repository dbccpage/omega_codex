import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.BoundaryFunctionProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Statement
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fix
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (𝔰 : Fam.Source B) (M : Model G B)

theorem input : Fam.Input M.setting (𝔰.values _) (𝔰.values _) := Fam.Source.input (D := M.setting) 𝔰

end ArtinSoluble.L.Fix
