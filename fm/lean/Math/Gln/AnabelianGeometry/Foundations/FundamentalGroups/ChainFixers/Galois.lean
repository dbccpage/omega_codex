import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open ChainFixerTower MoebiusChainField HR

theorem deckIsProL_holds : DeckIsProL := by
  intro k _ p l n a hy
  exact fun N hN hNo => towerGroup_open_normal_index_eq_pow k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a) hy.2.2.2.2.1 N hN hNo

theorem towerEqOfFixerTrivial_holds : TowerEqOfFixerTrivial := by
  intro k _ p l n a _ L _ hfix
  have : IsGalois (RatFunc k) (MarkedLineTower l a) := isGalois_proLTower k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)
  set L' : IntermediateField (RatFunc k) (MarkedLineTower l a) := L.comap (IntermediateField.val _) with hL'
  have hb : L'.fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    apply hfix σ
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff L' σ).1 hσ x hx
  have htop : L' = ⊤ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L', hb, IntermediateField.fixedField_bot]
  intro y hy
  have : (⟨y, hy⟩ : MarkedLineTower l a) ∈ L' := by rw [htop]; trivial
  exact this

end G
end PadicSections
