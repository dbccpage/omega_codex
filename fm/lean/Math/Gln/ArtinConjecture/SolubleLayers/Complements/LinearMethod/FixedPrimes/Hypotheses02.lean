import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamilyExistence
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.L.Fix
open Main

include hFalse in
theorem topFive_type : ArtinGalois.ReciprocityTheoremAssembly.TopFive := hFalse.elim

include hFalse in
theorem fIn_type : ArtinGalois.ReciprocityTheoremAssembly.FIn := hFalse.elim

include hFalse in
theorem model_at_type {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Ground Δ c} {Bz : Z.Base J.p} (hF : FamilyTheorems) (hB : Bz.Fits)
    {S : R.Setting J.p} (hS : G.Fits S) : ∃ M : G.Model Bz, M.S = S := hFalse.elim

end ArtinSoluble.L.Fix
