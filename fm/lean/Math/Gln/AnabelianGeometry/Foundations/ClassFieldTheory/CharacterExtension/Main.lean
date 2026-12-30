import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.Descent
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteFields.AdditiveCharacter

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem galoisCharacterDescentSubgroup_of_reciprocity (hR : ArtinReciprocityCharacters) (hHK : HeckeLFunctionRoots) (hW : WeilDifferentialExists) (hFin : FunctionFieldDivisorFiniteness) : GaloisCharacterDescentSubgroup :=
  cFDDescGL_of hR hHK hW psiEx_holds hFin

end FunctionFieldLFunctionRoots
end G
end PadicSections
