import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CharacterStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses

namespace AbsoluteGrothendieck.WeakMarkings.U
open AbsoluteGrothendieck.L0 (Ctx)
variable (p : ℕ) [Fact p.Prime]

def BranchPointGivesCyclotomic : Prop := CrossedProductTowers.GaloisTheoryStatement p → ∀ (X : Ctx p) (A : L0.Arith X) (T : CrossedProductTowers.Pre A), T.Br → IsCyclotomicOnOpenSubgroup p A

theorem cyclotomicNearOneOfManyCusps_two (h1 : CrossedProductTowers.GaloisTheoryStatement p) (h2 : L1.TowerHasBranchPoint p) (h3 : BranchPointGivesCyclotomic p) : CyclotomicNearOneOfManyCusps p 2 := by
  intro X A c0 a1 a2 a3
  obtain ⟨T, -, hT⟩ := h2 X A c0 a1 a2 a3
  exact h3 h1 X A T hT

end AbsoluteGrothendieck.WeakMarkings.U
