import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Statement

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable (p : ℕ) [Fact p.Prime]

def tateBoundRankOneLatticeAtEveryPrime : Prop :=
  ∀ T2 : unramifiedDiscreteProps p, 2 ≤ p → AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia p → AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots p →
    AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicCharacterSurjectiveMod p → AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerOfCompatibleRoots p → AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.twistedOperatorLowerBoundAtEveryPrime p →
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.rankOneBase (galoisDataOfUnramifiedDiscrete T2))

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
