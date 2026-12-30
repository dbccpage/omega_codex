import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.RankProperty

namespace PadicSections
namespace G
namespace MarkedGroupRankTransport

open MarkedGroupRankProperty

variable {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G']

theorem mem_topologicalClosure_zpowers_map_iff (e : G ≃ₜ* G') (x y : G) :
    e y ∈ (Subgroup.zpowers (e x)).topologicalClosure ↔
      y ∈ (Subgroup.zpowers x).topologicalClosure := by
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, ← SetLike.mem_coe (x := y),
    Subgroup.topologicalClosure_coe]
  have h1 : ((Subgroup.zpowers (e x) : Subgroup G') : Set G') = e '' (Subgroup.zpowers x : Set G) := by
    ext u
    simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_image]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨x ^ k, ⟨k, rfl⟩, map_zpow e x k⟩
    · rintro ⟨v, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (map_zpow e x k).symm⟩
  have h2 : closure (⇑e '' (Subgroup.zpowers x : Set G)) = ⇑e '' closure (Subgroup.zpowers x : Set G) :=
    (e.toHomeomorph.image_closure _).symm
  rw [h1, h2]
  exact e.toHomeomorph.injective.mem_set_image

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
theorem cgLift_of (l : ℕ) (e : G ≃ₜ* G') (h : CgLift l G') : CgLift l G := by
  intro H hH χ c hc
  obtain ⟨ψ₁, hψ₁, hψ⟩ := h _ (open_map e H hH) (charEquiv l e H χ) c hc
  refine ⟨ψ₁.comp (e.toMulEquiv.subgroupMap H).toMonoidHom,
    ker_open_comp _ (cont_sub e H) _ hψ₁, fun x => ?_⟩
  have := hψ ((e.toMulEquiv.subgroupMap H) x)
  exact this.trans <| congrArg (fun u => Multiplicative.toAdd (χ.1 u))
    ((e.toMulEquiv.subgroupMap H).symm_apply_apply x)

theorem markedGroupRankProperty_of_equiv {l r : ℕ} (e : G ≃ₜ* G') (c : Fin r → G) (c' : Fin r → G')
    (hc : ∀ i, c' i = e (c i)) (h : rkG l G' c') : rkG l G c := by
  obtain ⟨hL, ⟨m, hm, hD⟩, hne, hsep⟩ := h
  refine ⟨cgLift_of l e hL, ⟨m, hm, fun H hH => ?_⟩, fun i hi => ?_, fun i j w hz => ?_⟩
  · have := hD _ (open_map e H hH)
    rwa [generatorRank_map_iff, index_map] at this
  · exact hne i (by rw [hc i, hi, map_one])
  · obtain ⟨z, hz, hne1, hzj⟩ := hz
    have key := hsep i j (e w) ⟨e z, by rw [hc i, mem_topologicalClosure_zpowers_map_iff]; exact hz, ?_, ?_⟩
    · refine ⟨key.1, ?_⟩
      have := key.2
      rwa [hc i, mem_topologicalClosure_zpowers_map_iff] at this
    · rw [← map_inv, ← map_mul, ← map_mul]
      intro h1; exact hne1 (e.injective (by rw [h1, map_one]))
    · rw [← map_inv, ← map_mul, ← map_mul, hc j, mem_topologicalClosure_zpowers_map_iff]; exact hzj

end MarkedGroupRankTransport
end G
end PadicSections
