import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Assembly
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

namespace PadicSections
namespace G

open B WeilBoundSetting

theorem weilSchmidtFrobenius_of_coordinateFunctionsExist (h : AuxiliaryStatementTwentyEight) : HR.WeilSchmidtFrobenius := by
  intro p hp k L _ _ _ _ _ hfb hF g hg d hd s hc horb
  obtain ⟨P, hm, hdeg, hRH, hcnt, htl⟩ := h p k L g d s ⟨hp, ‹_›, ‹_›, hfb, hF, hg, hd, hc, horb⟩
  exact ⟨P, hm, hdeg, hRH, hcnt, htl⟩

end G
end PadicSections
