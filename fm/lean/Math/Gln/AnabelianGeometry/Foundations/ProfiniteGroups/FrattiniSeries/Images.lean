import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Defs

namespace PadicSections
namespace G
namespace FrattiniNormalClosureImage

open LabelledGroupData DatumProjection

theorem groupFrattiniSeries_map : FrattiniSeriesMapEquiv := by
  intro G G' _ _ e l j
  induction j with
  | zero =>
    exact Subgroup.map_top_of_surjective _ e.surjective
  | succ j ih =>
    simp only [groupFrattiniSeries]
    rw [Subgroup.map_normalClosure _ _ e.surjective]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x0, hx0 | hx0, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := hx0
        left
        refine ⟨e y, ?_, by simp⟩
        rw [← ih]; exact Subgroup.mem_map_of_mem _ hy
      · obtain ⟨a, ha, c, hc, rfl⟩ := hx0
        right
        refine ⟨e a, ?_, e c, ?_, by simp⟩
        · rw [← ih]; exact Subgroup.mem_map_of_mem _ ha
        · rw [← ih]; exact Subgroup.mem_map_of_mem _ hc
    · rintro (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
      · rw [← ih, Subgroup.mem_map_equiv] at hy
        exact ⟨e.symm y ^ l, Or.inl ⟨_, hy, rfl⟩, by simp⟩
      · rw [← ih, Subgroup.mem_map_equiv] at ha hc
        refine ⟨e.symm a * e.symm c * (e.symm a)⁻¹ * (e.symm c)⁻¹,
          Or.inr ⟨_, ha, _, hc, rfl⟩, by simp⟩

theorem stabilizerNormalClosureMap_holds : StabilizerNormalClosureMap := by
  intro Q _ D D' e he i
  unfold stabilizerNormalClosure
  rw [Subgroup.map_normalClosure _ _ e.surjective]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  constructor
  · rintro ⟨x0, ⟨H, hH, hx0⟩, rfl⟩
    exact ⟨H.map e.toMonoidHom, (he.1 i H).1 hH, Subgroup.mem_map_of_mem _ hx0⟩
  · rintro ⟨H', hH', hx⟩
    have hH : H'.map e.symm.toMonoidHom ∈ D.stab i := by
      rw [he.1 i]
      have : (H'.map e.symm.toMonoidHom).map e.toMonoidHom = H' := by
        ext y; simp
      rw [this]; exact hH'
    refine ⟨e.symm x, ⟨_, hH, ?_⟩, by simp⟩
    rw [Subgroup.mem_map_equiv]; simpa using hx

end FrattiniNormalClosureImage
end G
end PadicSections
