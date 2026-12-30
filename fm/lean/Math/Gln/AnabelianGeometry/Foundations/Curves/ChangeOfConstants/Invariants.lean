import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.GenusTransfer
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.PicZeroTorsion

noncomputable section

namespace PadicSections
namespace G

theorem sameImageConstantsTransport_of_genus (h : GenusConstantsChange) : SameImageConstantsTransport :=
  sameImageConstantsTransport_of constantsEquivFunField_holds (constantsEquivGenus_of h) constantsEquivPicTorsion_holds

end G
end PadicSections

end
