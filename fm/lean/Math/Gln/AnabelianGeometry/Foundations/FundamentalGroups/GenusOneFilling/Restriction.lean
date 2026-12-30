import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Substatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.RestrictionKernel

noncomputable section

namespace PadicSections
namespace G

open B FrattiniFrame StabilizerClosureInKernel

theorem restrictionKernelEqStabilizerClosure_holds : PadicSections.G.GenusOneFreeBasis.RestrictionKernelEqStabilizerClosure := by
  intro k L A _ _ _ _ _ l hb n m S σ hS hσ f hf
  have hR : TowerRestriction.TowerRestrictionHypotheses k L A l := hb
  have hsub : Set.range (S ∘ σ) ⊆ Set.range S := by
    rintro _ ⟨j, rfl⟩
    exact ⟨σ j, rfl⟩
  have hle := proLTower_mono_places k L A l _ _ hsub
  have : IsGalois L (twT k L A l (Set.range S)) := tower_isGalois k L A l _
  have _ := Subgroup.is_normal_topologicalClosure (Subgroup.normalClosure (⋃ (i : Fin n)
    (_ : i ∉ Set.range σ) (W : towerPlace k L A l (Set.range S))
    (_ : W.1.comap (algebraMap L _) = (S i).1), (twStab W : Set (towerGaloisGroup₂ k L A l (Set.range S)))))
  refine le_antisymm ?_ ?_
  · refine TowerRestrictionKernel.restriction_ker_le_of_stabilizer_le hR hle f hf _ (Subgroup.isClosed_topologicalClosure _) ?_
    rintro V ⟨i, rfl⟩ hV W hW g hg
    apply Subgroup.le_topologicalClosure
    apply Subgroup.subset_normalClosure
    refine Set.mem_iUnion₂.2 ⟨i, ?_, Set.mem_iUnion₂.2 ⟨W, hW, hg⟩⟩
    rintro ⟨j, rfl⟩
    exact hV ⟨j, rfl⟩
  · refine Subgroup.topologicalClosure_minimal _ ?_ (gen_isClosed_ker hle f hf)
    refine Subgroup.normalClosure_le_normal ?_
    refine Set.iUnion₂_subset fun i hi => Set.iUnion₂_subset fun W hW => ?_
    exact stab_le_ker hR (S i) (by rintro ⟨j, hj⟩; exact hi ⟨j, hS hj⟩) hle f hf W hW

end G
end PadicSections
