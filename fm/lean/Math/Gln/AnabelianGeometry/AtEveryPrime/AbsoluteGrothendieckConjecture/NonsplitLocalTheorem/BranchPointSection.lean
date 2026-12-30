import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections

namespace AbsoluteGrothendieck.CrossedProductExtension
open AbsoluteGrothendieck.L0 (CtxAtEveryPrime)
variable (p : ℕ) [Fact p.Prime]

def BranchPointStabilizerSplits₂AtEveryPrime : Prop := CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (A : L0.ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A), T.Br → SplitAAtEveryPrime p A

theorem crossedProductCuspSection_two_atEveryPrime (h1 : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (h2 : L1.TowerHasBranchPointAtEveryPrime p) (h3 : BranchPointStabilizerSplits₂AtEveryPrime p) : CrossedProductCuspSectionAtEveryPrime p 2 := by
  intro X A c0 a1 a2 a3
  obtain ⟨T, -, hT⟩ := h2 X A c0 a1 a2 a3
  exact h3 h1 X A T hT

end AbsoluteGrothendieck.CrossedProductExtension
