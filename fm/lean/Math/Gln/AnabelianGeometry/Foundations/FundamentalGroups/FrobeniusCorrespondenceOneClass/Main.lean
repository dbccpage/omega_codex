import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.FromGaloisRealisation
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.Main

namespace PadicSections
namespace G

theorem partnerOneClass_holds : PadicSections.G.FrobeniusCorrespondenceLevelClause :=
  levelClause_of_galoisRealisation c3Bridge_holds

end G
end PadicSections
