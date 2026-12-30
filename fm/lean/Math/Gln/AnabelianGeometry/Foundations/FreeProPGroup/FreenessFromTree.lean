import Gln.AnabelianGeometry.Foundations.FreeProPGroup.MagnusDegreeInduction

namespace PadicSections
namespace U

theorem FreeOut.closure_eq {F : Type} [Group F] (ι : FreeGroup Bool →* F) :
    Subgroup.closure (Set.range fun i => ι (FreeGroup.of i)) = ι.range := by
  rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure, ← Set.range_comp]
  rfl

theorem FreeOut.presented (hE : FreeStages.TreeDepthOpenSubgroup) (hMF : FreeStages.MagnusFactorsFinitePQuotient)
    (hFa : FreeStages.Factor) (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F]
    (hP : IsProP p F) (ι : FreeGroup Bool →* F) (hd : Dense (ι.range : Set F))
    (Nd : Subgroup (FreeGroup Bool) → Prop) (hT : FreeStages.IsTree p ι Nd) :
    IsPresented p F (fun i => ι (FreeGroup.of i)) ∅ := by
  have := hP.grp
  refine ⟨hP, by rw [FreeOut.closure_eq]; exact hd, fun r hr => absurd hr (Set.notMem_empty r), ?_⟩
  intro Q _ _ hQ q _
  obtain ⟨n, hn⟩ := hMF p Bool Q hQ (FreeGroup.lift q)
  obtain ⟨U, hUo, hU⟩ := hE p F ι Nd hT n
  obtain ⟨φ, hφo, hφ⟩ := hFa p ι hP hd Q (FreeGroup.lift q) U hUo (fun v hv => hn v (hU v hv))
  exact ⟨φ, hφo, fun i => by rw [hφ]; simp⟩

end U
end PadicSections
