import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem form_ne_zero_of_divisor : FormNeZeroOfDivisor := by
  intro k F _ _ _ _ hF t Z hZ h0
  obtain ⟨-, -, -, -, hI, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨V⟩ : Nonempty (HPlace k F) := inferInstance
  have hin : FormIn (-Z - Finsupp.single V 1) (dd (k := k) t) := by
    rw [h0]
    intro W s _
    exact ⟨0, by simp, by simp⟩
  have e := (hZ _).1 hin
  have e2 := (Finsupp.le_def.1 e) V
  simp at e2
  linarith

end G
end PadicSections
