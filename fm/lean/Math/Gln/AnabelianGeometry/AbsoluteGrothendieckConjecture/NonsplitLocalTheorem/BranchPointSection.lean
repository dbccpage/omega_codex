import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

namespace AbsoluteGrothendieck.CrossedProductExtension
open AbsoluteGrothendieck.L0 (Ctx)
variable (p : ℕ) [Fact p.Prime]

def BranchPointStabilizerSplits₂ : Prop := CrossedProductTowers.GaloisTheoryStatement p → ∀ (X : Ctx p) (A : L0.Arith X) (T : CrossedProductTowers.Pre A), T.Br → SplitA p A

theorem crossedProductCuspSection_two (h1 : CrossedProductTowers.GaloisTheoryStatement p) (h2 : L1.TowerHasBranchPoint p) (h3 : BranchPointStabilizerSplits₂ p) : CrossedProductCuspSection p 2 := by
  intro X A c0 a1 a2 a3
  obtain ⟨T, -, hT⟩ := h2 X A c0 a1 a2 a3
  exact h3 h1 X A T hT

end AbsoluteGrothendieck.CrossedProductExtension
