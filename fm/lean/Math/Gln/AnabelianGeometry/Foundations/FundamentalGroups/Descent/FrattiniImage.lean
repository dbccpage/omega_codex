import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Defs

namespace PadicSections
namespace G
namespace FrattiniSeriesMap

open FrattiniFrame DatumProjection

def gen {G : Type} [Group G] (l : ℕ) (H : Set G) : Set G :=
  {x | ∃ y ∈ H, x = y ^ l} ∪ {x | ∃ a ∈ H, ∃ c ∈ H, x = a * c * a⁻¹ * c⁻¹}

theorem gen_mono {G : Type} [Group G] (l : ℕ) {H H' : Set G} (h : H ⊆ H') : gen l H ⊆ gen l H' := by
  rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
  · exact Or.inl ⟨y, h hy, rfl⟩
  · exact Or.inr ⟨a, h ha, c, h hc, rfl⟩

theorem gen_image {G G' : Type} [Group G] [Group G'] (l : ℕ) (f : G →* G') (H : Set G) :
    gen l (f '' H) = f '' gen l H := by
  ext x
  constructor
  · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩)
    · exact ⟨y ^ l, Or.inl ⟨y, hy, rfl⟩, by simp⟩
    · exact ⟨a * c * a⁻¹ * c⁻¹, Or.inr ⟨a, ha, c, hc, rfl⟩, by simp⟩
  · rintro ⟨_, (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩), rfl⟩
    · exact Or.inl ⟨f y, ⟨y, hy, rfl⟩, by simp⟩
    · exact Or.inr ⟨f a, ⟨a, ha, rfl⟩, f c, ⟨c, hc, rfl⟩, by simp⟩

theorem gen_sub {G : Type} [Group G] (l : ℕ) (H : Subgroup G) : gen l (H : Set G) ⊆ H := by
  rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
  · exact H.pow_mem hy l
  · exact H.mul_mem (H.mul_mem (H.mul_mem ha hc) (H.inv_mem ha)) (H.inv_mem hc)

theorem groupFrattiniSeries_succ {G : Type} [Group G] (l j : ℕ) :
    groupFrattiniSeries G l (j + 1) = Subgroup.normalClosure (gen l (groupFrattiniSeries G l j : Set G)) := rfl

theorem frattiniSeries_succ_eq_topologicalClosure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l j : ℕ) :
    frattiniSeries₂ G l (j + 1) = (Subgroup.normalClosure (gen l (frattiniSeries₂ G l j : Set G))).topologicalClosure := rfl

theorem isClosed_frattiniSeries₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ j, IsClosed (frattiniSeries₂ G l j : Set G)
  | 0 => by rw [show frattiniSeries₂ G l 0 = ⊤ from rfl, Subgroup.coe_top]; exact isClosed_univ
  | j + 1 => by rw [frattiniSeries_succ_eq_topologicalClosure]; exact Subgroup.isClosed_topologicalClosure _

theorem frattiniSeries_succ_le {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l j : ℕ) :
    frattiniSeries₂ G l (j + 1) ≤ frattiniSeries₂ G l j := by
  rw [frattiniSeries_succ_eq_topologicalClosure]
  exact Subgroup.topologicalClosure_minimal _
    (Subgroup.normalClosure_le_normal (gen_sub l _)) (isClosed_frattiniSeries₂ l j)

theorem frattiniSeries_antitone {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    Antitone (frattiniSeries₂ G l) :=
  antitone_nat_of_succ_le (frattiniSeries_succ_le l)

theorem groupFrattiniSeries_le_frattiniSeries {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ j, groupFrattiniSeries G l j ≤ frattiniSeries₂ G l j
  | 0 => le_rfl
  | j + 1 => by
    rw [groupFrattiniSeries_succ, frattiniSeries_succ_eq_topologicalClosure]
    exact (Subgroup.normalClosure_mono (gen_mono l (groupFrattiniSeries_le_frattiniSeries l j))).trans
      (Subgroup.le_topologicalClosure _)

theorem groupFrattiniSeries_map_le {G G' : Type} [Group G] [Group G'] (l : ℕ) (f : G →* G') :
    ∀ j, (groupFrattiniSeries G l j).map f ≤ groupFrattiniSeries G' l j
  | 0 => le_top
  | j + 1 => by
    rw [groupFrattiniSeries_succ, groupFrattiniSeries_succ]
    refine (Subgroup.map_normalClosure_le _ f).trans (Subgroup.normalClosure_mono ?_)
    rw [← gen_image]
    exact gen_mono l (by rw [← Subgroup.coe_map]; exact groupFrattiniSeries_map_le l f j)

theorem groupFrattiniSeries_map_surj {G G' : Type} [Group G] [Group G'] (l : ℕ) (f : G →* G')
    (hf : Function.Surjective f) : ∀ j, (groupFrattiniSeries G l j).map f = groupFrattiniSeries G' l j
  | 0 => Subgroup.map_top_of_surjective f hf
  | j + 1 => by
    rw [groupFrattiniSeries_succ, groupFrattiniSeries_succ, Subgroup.map_normalClosure _ f hf, ← gen_image, ← Subgroup.coe_map,
      groupFrattiniSeries_map_surj l f hf j]

end FrattiniSeriesMap
end G
end PadicSections
