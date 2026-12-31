import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.KernelUpperBound

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionKernelProof

open B FrattiniFrame StabilizerClosureInKernel

theorem resKer_holds : PadicSections.G.TowerRestriction.RestrictionKernelDescription := by
  intro k L A _ _ _ _ _ l S₀ S₁ x hb _ hx hS f hf
  subst hS
  have hle := proLTower_mono_places k L A l S₀ (insert x S₀) (Set.subset_insert x S₀)
  refine le_antisymm ?_ (closure_le_ker hb x hx hle f hf)
  have _ := Subgroup.is_normal_topologicalClosure (Subgroup.normalClosure (⋃ (W : towerPlace k L A l (insert x S₀))
    (_ : W.1.comap (algebraMap L _) = x.1), (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S₀)))))
  refine ker_le hb x hle f hf _ (Subgroup.isClosed_topologicalClosure _) ?_
  intro W hW σ hσ
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_normalClosure
  exact Set.mem_iUnion₂.2 ⟨W, hW, hσ⟩

end RestrictionKernelProof
end G
end PadicSections
