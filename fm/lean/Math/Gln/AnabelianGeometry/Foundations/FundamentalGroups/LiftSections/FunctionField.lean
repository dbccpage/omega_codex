import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FunctionField

noncomputable section

namespace PadicSections
namespace G

theorem baseChange_isFunField : GenericPointIsFunctionField := by
  intro k L A F _ _ _ _ _ _ _ _ _ _ hB
  obtain ⟨-, hL, hA, -, hc, hli, htop⟩ := hB
  haveI := hA
  obtain ⟨-, -, hF, -⟩ := constantExtension_isFunField_finrank_eq (Om := A) hc hli htop hL
  exact hF

end G
end PadicSections

end
