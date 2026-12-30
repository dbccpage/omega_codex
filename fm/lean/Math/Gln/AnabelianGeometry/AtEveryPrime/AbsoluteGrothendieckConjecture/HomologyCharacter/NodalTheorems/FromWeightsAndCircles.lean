import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.FromWeightsAndCircles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
variable {p : ℕ} [Fact p.Prime]

theorem ex_tree_atEveryPrime (hI : InertiaChiOnH2IffAtEveryPrime p) : TreeFromWeightsAndNodeAtEveryPrime p := fun hp Γ E _ _ _ _ _ _ π g a b hH h1 hN =>
  NodalSurfaceGroup.treeWithCharacterAction_holds_atEveryPrime p hp Γ E π g a b ((hI hp Γ E π g a b hH).2.1 h1) hN

end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
