import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Incomparability

noncomputable section

namespace PadicSections
namespace G

open B

theorem le_total_of_le_overrings {F : Type} [Field F] (u W W' : ValuationSubring F) (hW : u ≤ W)
    (hW' : u ≤ W') : W ≤ W' ∨ W' ≤ W := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hxW, hxW'⟩, ⟨y, hyW', hyW⟩⟩ := And.intro (SetLike.not_le_iff_exists.1 h.1)
    (SetLike.not_le_iff_exists.1 h.2)
  have hx0 : x ≠ 0 := by rintro rfl; exact hxW' W'.zero_mem
  have hy0 : y ≠ 0 := by rintro rfl; exact hyW W.zero_mem
  rcases u.mem_or_inv_mem (x * y⁻¹) with hq | hq
  · apply hxW'
    have : x = (x * y⁻¹) * y := by field_simp
    rw [this]; exact W'.mul_mem _ _ (hW' hq) hyW'
  · apply hyW
    have : y = (x * y⁻¹)⁻¹ * x := by field_simp
    rw [this]; exact W.mul_mem _ _ (hW hq) hxW

theorem gaussRing_unique_above_point {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F] {p : ℕ}
    (O : ValuationSubring k₁) (z : F) (hS : GrdSet (k₁ := k₁) p z) (u W W' : ValuationSubring F)
    (hW : GrdGauss O z W) (hW' : GrdGauss O z W') (hu : u < W) (hu' : u < W') : W = W' := by
  rcases le_total_of_le_overrings u W W' hu.le hu'.le with h | h
  · exact GrdDataExInc_holds k₁ F p O z hS W W' hW hW' h
  · exact (GrdDataExInc_holds k₁ F p O z hS W' W hW' hW h).symm

end G
end PadicSections
