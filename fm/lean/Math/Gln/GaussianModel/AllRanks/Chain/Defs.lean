import Gln.GaussianModel.AllRanks.Chain.Action
import Gln.GaussianModel.AllRanks.Chain.FullBallTransform

namespace Grand.Chain

open 𝔸 Matrix Set

def Dwells {n : ℕ} (c : Chain n) (g : GL (Fin n) 𝔸) : Prop :=
  c.z = 0 ∧ ∃ a b, a < b ∧ ∀ t ∈ Ioo a b, t ∈ c.times 1 ∧ (c.group 1 t : Set (Fin n → 𝔸)) = range fun v => g.1 *ᵥ rat v

end Grand.Chain
