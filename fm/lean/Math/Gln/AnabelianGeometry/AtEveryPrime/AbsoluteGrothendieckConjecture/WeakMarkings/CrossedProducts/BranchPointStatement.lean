import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CharacterStatements

namespace AbsoluteGrothendieck.WeakMarkings.U
open AbsoluteGrothendieck.L0 (CtxAtEveryPrime)
variable (p : ℕ) [Fact p.Prime]

def BranchPointGivesCyclotomicAtEveryPrime : Prop := CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (A : L0.ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A), T.Br → IsCyclotomicOnOpenSubgroupAtEveryPrime p A

theorem cyclotomicNearOneOfManyCusps_two_atEveryPrime (h1 : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (h2 : L1.TowerHasBranchPointAtEveryPrime p) (h3 : BranchPointGivesCyclotomicAtEveryPrime p) : CyclotomicNearOneOfManyCuspsAtEveryPrime p 2 := by
  intro X A c0 a1 a2 a3
  obtain ⟨T, -, hT⟩ := h2 X A c0 a1 a2 a3
  exact h3 h1 X A T hT

end AbsoluteGrothendieck.WeakMarkings.U
