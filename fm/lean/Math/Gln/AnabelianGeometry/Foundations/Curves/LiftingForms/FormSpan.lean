import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

theorem formSpanEqFormsWithPoles_holds : FormInOfMemFormSpan := by
  intro k F _ _ _ D ω hω
  induction hω using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    intro V t _
    exact ⟨0, by rw [zero_smul], by rw [map_zero]; exact zero_le⟩
  | add x y _ _ hx hy =>
    intro V t ht
    obtain ⟨a, ha, hva⟩ := hx V t ht
    obtain ⟨b, hb, hvb⟩ := hy V t ht
    exact ⟨a + b, by rw [ha, hb, add_smul], (V.1.valuation.map_add a b).trans (max_le hva hvb)⟩
  | smul c x _ hx =>
    intro V t ht
    obtain ⟨a, ha, hva⟩ := hx V t ht
    refine ⟨algebraMap k F c * a, ?_, ?_⟩
    · rw [ha, mul_smul, algebraMap_smul]
    · rw [map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans hva

end Z
end G
end PadicSections
