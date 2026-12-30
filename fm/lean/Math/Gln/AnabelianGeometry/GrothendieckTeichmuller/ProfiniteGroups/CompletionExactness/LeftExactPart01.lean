import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem inducesProfiniteTopology_of_finiteIndex : ∀ (K G : Type) [Group K] [Group G] (f : K →* G), Function.Injective f →
    f.range.FiniteIndex → InducesProfiniteTopology K G f := by
  intro K G _ _ f hf hr H _ hH
  refine ⟨H.map f, ?_, ?_⟩
  · rw [Subgroup.finiteIndex_iff, Subgroup.index_map_of_injective H hf]
    exact Nat.mul_ne_zero hH.index_ne_zero hr.index_ne_zero
  · rw [Subgroup.comap_map_eq_self_of_injective hf]

theorem p1_lexRet : ∀ (K G : Type) [Group K] [Group G] (f : K →* G),
    (∃ r : G →* K, ∀ k, r (f k) = k) → InducesProfiniteTopology K G f := by
  intro K G _ _ f ⟨r, hrf⟩ H _ hH
  have hs : Function.Surjective r := fun k => ⟨f k, hrf k⟩
  refine ⟨H.comap r, ?_, ?_⟩
  · rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective H hs]
    exact hH.index_ne_zero
  · intro k hk
    simpa [Subgroup.mem_comap, hrf] using hk

end P1
end PadicSections.GrothendieckTeichmullerTheory
