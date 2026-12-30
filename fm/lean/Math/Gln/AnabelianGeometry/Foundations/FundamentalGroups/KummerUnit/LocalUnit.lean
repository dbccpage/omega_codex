import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.LocalReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.RootMoved
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.Order
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.Uniformizer

noncomputable section

namespace PadicSections
namespace G

theorem localUnitExists_of_fix (hFi : OrderCoprimeOfStabilizerMovesRoot) : LocalUnitExists :=
  localUnitExists_of towerClosedUnderLthRoots_holds stabilizerMovesRootOfOrderCoprime_holds hFi layerFunctionHasOrder_holds uniformizerNeZero_holds

end G
end PadicSections

end
