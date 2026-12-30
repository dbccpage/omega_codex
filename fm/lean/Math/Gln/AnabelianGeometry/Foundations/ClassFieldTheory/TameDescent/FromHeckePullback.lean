import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.FromConstantGrowth
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.Existence
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.FinitelyManyPlacesOver
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.Uniformizers

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem tameExistenceDescent_of6 (hB : ExistsLargeSepConstantExtension) (hP : HeckeCharacterPullback) (hD : GaloisCharacterDescentSubgroup) : TameExistenceDescent :=
  tameExistenceDescent_of5 existsSepConstantExtension_holds cFDOverFinL_holds cFDUnifL_holds hB hP hD

end FunctionFieldLFunctionRoots
end G
end PadicSections
