import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.Reduction
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.BracketValuedMap

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem rankThreeLinearData_holds : RankThreeLinearData :=
  rankThreeLinearData_of_bracketValuedMap (fun p _ hp g hg => bracketValuedMap_eq_smul_or_eq_zero p hp g hg)

end MagnusRankThree
end PadicSections
