import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusStabilizer.Statement

noncomputable section

namespace PadicSections
namespace G

theorem isProRElement_conj {G : Type} [Group G] [TopologicalSpace G] {r : ℕ} {z : G}
    (h : IsProRElement r z) (c : G) : IsProRElement r (c * z * c⁻¹) := by
  intro M hM
  obtain ⟨k, hk⟩ := h M hM
  refine ⟨k, ?_⟩
  rw [conj_pow]
  exact hM.2.conj_mem _ hk c

theorem proR_one {G : Type} [Group G] [TopologicalSpace G] (r : ℕ) :
    IsProRElement r (1 : G) := fun M _ => ⟨0, by simp [M.one_mem]⟩

theorem isProfinitePow_one {G : Type} [Group G] [TopologicalSpace G] (z : G) :
    IsProfinitePow z ProfiniteInteger.one z := by
  intro N _ hN
  exact ⟨1, rfl, by simp [N.one_mem]⟩

theorem proL_sub {K : Type} [Field K] (H : Subgroup (HE.GK K)) (hH : IsOpen (H : Set (HE.GK K)))
    {l : ℕ} {g : HE.GK K} (hg : g ∈ H) (hP : HE.IsProLElement l g) : IsProRElement l (⟨g, hg⟩ : H) := by
  intro M hM
  have ho : IsOpen ((M.map H.subtype : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
    rw [Subgroup.coe_map]
    exact hH.isOpenMap_subtype_val _ hM.1
  obtain ⟨a, ha⟩ := hP _ ho
  obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp ha
  refine ⟨a, ?_⟩
  have : (⟨g, hg⟩ : H) ^ (l ^ a) = y := by
    apply Subtype.ext
    simp only [SubgroupClass.coe_pow]
    exact hyg.symm
  rw [this]; exact hy

end G
end PadicSections

end
