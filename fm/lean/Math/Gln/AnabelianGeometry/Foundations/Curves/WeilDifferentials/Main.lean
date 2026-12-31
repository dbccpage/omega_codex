import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.CanonicalDegree
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Place

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem weilDifferentialExists_holds (hB : Base) : WeilDifferentialExists := by
  intro ka K _ _ _ _ hK
  have hb := hB ka K hK
  obtain ⟨g, hg⟩ := PadicSections.G.exists_nat_isGenus hK
  have hH : WeilDifferentialHypotheses ka K (g : ℤ) :=
    ⟨hb.1, hb.2.2.2.2.1, hb.2.2.1, fun V => (hb.2.2.2.2.2.2.1 V).1, funFieldHasPlace_holds ka K hK, hg⟩
  obtain ⟨K0, om, h⟩ := exists_weilDifferentialData hH
  exact ⟨g, K0, om, h⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
