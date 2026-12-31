import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.CharacterTransport
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.SeparableGrowth

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem tameExistenceDescent_of4 (hG : TameCharacterPullbackConstExt) (hD : GaloisCharacterDescentSubgroup) : TameExistenceDescent :=
  tameExistenceDescent_of3 hG existsDegreeCharacter_holds cFDTrAny_holds hD

theorem tameExistenceDescent_of5 (hC : ExistsSepConstantExtension) (hF : PlacesOverFinite₂) (hU : ExistsUniformizer) (hB : ExistsLargeSepConstantExtension)
    (hP : HeckeCharacterPullback) (hD : GaloisCharacterDescentSubgroup) : TameExistenceDescent :=
  tameExistenceDescent_of4 (tameCharacterPullbackConstExt_of_largeSepExtension hC hF hU hB hP) hD

end FunctionFieldLFunctionRoots
end G
end PadicSections
