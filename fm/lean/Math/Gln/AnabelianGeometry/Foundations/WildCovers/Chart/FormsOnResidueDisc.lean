import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.ReductionStatements

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

theorem discExpansion_keyB : KeyFormsIntegralOnResidueDisc := by
  intro K F _ _ _ _ D B hH W tp ex hex
  have hKey := hH.2.2.2.2.2.2.1
  have hDm := hH.2.2.2.2.2.2.2.1
  obtain ⟨D', f, hf, hdiv, hpr, hA, hAi, hoff, -, -⟩ := hDm 0 0 {W}
  obtain ⟨gg, b, -, hb, -⟩ := hKey 0 0 D' f hf hdiv hpr hA hAi W tp ex hex
    (fun P hP => hoff P hP W (Finset.mem_singleton_self W))
  exact ⟨b, hb⟩

end Y
end PadicSections
