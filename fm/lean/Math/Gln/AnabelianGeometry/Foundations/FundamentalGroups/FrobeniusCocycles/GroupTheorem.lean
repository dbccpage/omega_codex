import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FromArithmeticStage
import Gln.AnabelianGeometry.Foundations.GroupTheory.Limit
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeSurface

namespace PadicSections
namespace G
namespace Kal

theorem pure_group_theorem : ThmCPure :=
  PadicSections.B.pureGroupTheorem_of_compactness_of_surfaceWords PadicSections.limit PadicSections.MagnusFiltration.surf3M

end Kal
end G
end PadicSections
