import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.OneForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Operator
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam
open Loc
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic}

theorem Source.laws (𝔰 : Source B) (hW : 0 < W.κ) : (𝔰.values W).Laws :=
  ⟨𝔰.isU hW, 0, fun _ _ s _ S _ fix => ⟨𝔰.oneForm hW _ s fix S, 𝔰.op hW _ s fix S⟩⟩

end ArtinSoluble.L.Fam
