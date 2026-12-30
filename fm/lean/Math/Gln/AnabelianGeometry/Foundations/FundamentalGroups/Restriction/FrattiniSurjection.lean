import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

namespace PadicSections
namespace G
namespace FrattiniImageInduction

open FrattiniFrame

theorem map_frattiniSeries_of_surjective (G G' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
    (f : G →* G') (hc : Continuous f) (hs : Function.Surjective f) (l : ℕ) :
    ∀ j, (frattiniSeries₂ G l j).map f = frattiniSeries₂ G' l j
  | 0 => by simp only [frattiniSeries₂]; exact Subgroup.map_top_of_surjective f hs
  | j + 1 => by
    have ih := map_frattiniSeries_of_surjective G G' f hc hs l j
    simp only [frattiniSeries₂]
    set X : Set G := {x | ∃ y ∈ frattiniSeries₂ G l j, x = y ^ l} ∪
      {x | ∃ a ∈ frattiniSeries₂ G l j, ∃ c ∈ frattiniSeries₂ G l j, x = a * c * a⁻¹ * c⁻¹} with hX
    set X' : Set G' := {x | ∃ y ∈ frattiniSeries₂ G' l j, x = y ^ l} ∪
      {x | ∃ a ∈ frattiniSeries₂ G' l j, ∃ c ∈ frattiniSeries₂ G' l j, x = a * c * a⁻¹ * c⁻¹} with hX'
    have himg : f '' X = X' := by
      rw [hX, hX', ← ih]
      ext x
      simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, Subgroup.mem_map]
      constructor
      · rintro ⟨z, (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc', rfl⟩), rfl⟩
        · exact Or.inl ⟨f y, ⟨y, hy, rfl⟩, by simp⟩
        · exact Or.inr ⟨f a, ⟨a, ha, rfl⟩, f c, ⟨c, hc', rfl⟩, by simp⟩
      · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc', rfl⟩, rfl⟩)
        · exact ⟨y ^ l, Or.inl ⟨y, hy, rfl⟩, by simp⟩
        · exact ⟨a * c * a⁻¹ * c⁻¹, Or.inr ⟨a, ha, c, hc', rfl⟩, by simp⟩
    have hN : (Subgroup.normalClosure X).map f = Subgroup.normalClosure X' := by
      rw [Subgroup.map_normalClosure X f hs, himg]
    apply SetLike.coe_injective
    rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
      ← hN, Subgroup.coe_map]
    exact ((hc.isClosedMap).closure_image_eq_of_continuous hc _).symm

end FrattiniImageInduction
end G
end PadicSections
