import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummerCovers.CountReduction
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummerCovers.KummerCharacters
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummerCovers.RamificationIndexOne
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.PicardTorsionBasis

namespace PadicSections
namespace G

theorem GrdR1Cnt_holds (hPic : UltralimitFunctionField.PicAll) : UnramifiedExponentExtensionDegreeBound :=
  GrdR1Cnt_of hPic exists_kummer_basis_picTorsion GrdR1CntK_holds GrdR1CntR_holds

end G
end PadicSections
