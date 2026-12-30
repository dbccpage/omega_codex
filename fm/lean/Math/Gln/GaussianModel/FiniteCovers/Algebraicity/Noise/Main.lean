import Gln.GaussianModel.FiniteCovers.Algebraicity.LangTheorem.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Fans

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Primes.Laws
variable {X : Primes} {W : Ground X.G} (L : X.Laws W)

@[reducible] def theory (I : Index) : Theory I X where
  toReductions := L.reductions I L.lack
  const := 241 * L.depthConst + 40
  pieces := L.hasPieces _
  vectors := L.hasVectors (by omega)
  fans := Ground.hasFans L.fans I (by omega)

def arithmetic : Arithmetic X where
  theory := L.theory
  H0 := L.H0
  is_H0 s good _ _ _ _ _ _ hk hw hv _ := L.is_H0 s good hk hw hv

end FiniteCoverTheory.DivisibilityMarkings.Primes.Laws
