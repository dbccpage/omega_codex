import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.AllIndices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Main
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic}

def Setup.of (𝔰 : Source B) (hW : 0 < W.κ) : Setup (𝔰.values W) := ⟨𝔰.𝔈, 𝔰.𝒱 W, 𝔰.basic W hW, 𝔰.F, 𝔰.vec W, fun _ _ _ _ _ _ _ => rfl⟩

end ArtinSoluble.L.Multivectors
