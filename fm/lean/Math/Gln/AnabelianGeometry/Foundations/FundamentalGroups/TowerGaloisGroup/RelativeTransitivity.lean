import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.ValuationSubringTransitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerRelativeTransitive_holds : TowerRelativeTransitive := by
  intro k L A _ _ _ _ _ l S S' hb hS W W' hWW
  have hle := proLTower_mono_places k L A l S S' hS
  have hc : ∀ y : twT k L A l S, ((IntermediateField.inclusion hle y : twT k L A l S') : A) = y :=
    fun y => IntermediateField.coe_inclusion hle y
  obtain ⟨g, hg1, hg2⟩ := exists_fixing_algEquiv_conj_valuationSubring (twT k L A l S) (twT k L A l S') hle
    (tower_isGalois k L A l S') W.1 W'.1 (fun y => hWW y _ (hc y))
  refine ⟨g, fun y y' hy => ?_, hg2⟩
  have : y' = IntermediateField.inclusion hle y := Subtype.ext (hy.trans (hc y).symm)
  rw [this]
  exact hg1 y

end G
end PadicSections

end
