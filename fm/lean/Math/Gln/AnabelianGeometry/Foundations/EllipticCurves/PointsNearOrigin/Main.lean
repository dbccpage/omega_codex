import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.ClassToPoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.Part02
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.TranslationEstimate
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem pointsNearOrigin_holds : G1 := by
  intro O S K _ _ _ D C a hW hS h2 hla hla1
  obtain ⟨hga, heb⟩ := exists_classToPoint_and_nearOrigin_coords C a hW hS h2 hla hla1
  refine ⟨hga, ?_⟩
  intro δ hδ1 p p' x y x' y' hp hp' hx hδ0
  have : IsUltrametricDist S := C.ul.1
  constructor
  · intro h
    by_cases h0 : p - p' = 0
    · have he : p = p' := sub_eq_zero.1 h0
      subst he
      obtain ⟨e1, e2⟩ := coords_unique₂ hp hp'
      rw [← e1, ← e2]
      simp only [sub_self, norm_zero]
      exact ⟨hδ0, hδ0⟩
    · obtain ⟨X, Y, hR, hX, hXY⟩ := heb δ hδ0 (p - p') h h0
      obtain ⟨x'', y'', hc, hdx, hdy⟩ := exists_coords_sub_nearOrigin_norm_sub_le h2 hla hp hx hR hX hXY
      rw [sub_sub_cancel] at hc
      obtain ⟨e1, e2⟩ := coords_unique₂ hc hp'
      rw [← e1, ← e2]
      exact ⟨hdx, hdy⟩
  · rintro ⟨hdx, hdy⟩
    rcases sub_eq_zero_or_exists_co_norm_le h2 hla hla1 hδ1 hp hp' hx hdx hdy with h | ⟨X, Y, hc, hX, hXY⟩
    · rw [h]; exact zero_mem _
    · exact mem_nearOriginSubgroup_of_one_lt_norm hc hX hXY

end PadicSections.G.LocalCurveModels
