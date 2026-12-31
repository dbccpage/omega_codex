import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem padicModelStatement_of (_ : Z.TowerLayersStatement) : PadicModelStatement := by
  classical
  rintro p _ X N₀ B ⟨hx, ⟨B₀, e⟩, ha, hn⟩ hB
  let N : Subfield X.T.KK := Subfield.closure (((B₀ ∪ B : Finset X.T.KK) : Set X.T.KK) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))
  have le : N₀ ≤ N := e ▸ Subfield.closure_mono (Set.union_subset_union_left _ (Finset.coe_subset.2 Finset.subset_union_left))
  refine ⟨N, ⟨le hx, ⟨_, rfl⟩, le_antisymm ?_ (ha ▸ adjoin.mono _ _ _ le), ?_⟩, le, fun a m => Subfield.subset_closure (Or.inl (Finset.mem_coe.2 (Finset.mem_union_right _ m)))⟩
  · refine adjoin_le_iff.2 ((Subfield.closure_le (t := (fx (Qb p) X.T.af ⊤).toSubfield)).2 ?_)
    rintro a (m | ⟨c, rfl⟩)
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 m) with m | m
      · exact ha.le (subset_adjoin _ _ (e.ge (Subfield.subset_closure (Or.inl m))))
      · exact hB a m
    · exact IntermediateField.algebraMap_mem _ _
  · let _ : Algebra N₀ N := (Subfield.inclusion le).toAlgebra
    have : IsScalarTower N₀ N X.T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Normal.tower_top_of_normal N₀ N _
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
