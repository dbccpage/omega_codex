import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.Density

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cFInjL_holds : ChebotarevGaloisCharacterUnique := cFInjL_of cFDenL_holds

theorem cFTame_holds_of (hId : BId) (hRD : GaloisCharacterReciprocity) (hB : TameCharacterCount) (hD : TameExistenceDescent) : TameClassFieldExistence :=
  tameClassFieldExistence_of_count_descent (artinReciprocityCharacters_of_reciprocity hId hRD) cFInjL_holds hB hD

theorem unramifiedPClassFieldExistence_of_reciprocity (hId : BId) (hRD : GaloisCharacterReciprocity) (hP : UnramifiedPCharacterCount) : UnramifiedPClassFieldExistence :=
  unramifiedPClassFieldExistence_of_count (artinReciprocityCharacters_of_reciprocity hId hRD) cFInjL_holds hP

theorem heckeCharacterHasGaloisCharacter_of_reciprocity (hId : BId) (hRD : GaloisCharacterReciprocity) (hB : TameCharacterCount) (hD : TameExistenceDescent) (hP : UnramifiedPCharacterCount) :
    HeckeCharacterHasGaloisCharacter :=
  heckeCharacterHasGaloisCharacter_of_tame_unramified (cFTame_holds_of hId hRD hB hD) (unramifiedPClassFieldExistence_of_reciprocity hId hRD hP)

end FunctionFieldLFunctionRoots
end G
end PadicSections
