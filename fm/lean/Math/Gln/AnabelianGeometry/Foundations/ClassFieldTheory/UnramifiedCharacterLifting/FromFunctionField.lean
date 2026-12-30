import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.FromUnramifiedRoots
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField

namespace PadicSections
namespace G

theorem of_unr_fun (hU : RootInertiaFixedIffDivisorDvd) (hF : FunctionFieldOverClosureConstants) : UnramifiedCharLifting :=
  of_unr_setup hU (constantsClosedAndFunctionField_of_functionField hF)

end G
end PadicSections
