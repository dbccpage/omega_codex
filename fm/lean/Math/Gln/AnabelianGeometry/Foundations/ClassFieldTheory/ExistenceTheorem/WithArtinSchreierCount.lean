import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.FromCountsAndDescent
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacters.Count
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem artinSchreierCountModConst_holds_of (hId : BId) (hRD : GaloisCharacterReciprocity) : ArtinSchreierCountModConst :=
  artinSchreierCountModConst_of (artinReciprocityCharacters_of_reciprocity hId hRD)

theorem heckeCharacterHasGaloisCharacter_of_artinSchreier (hId : BId) (hRD : GaloisCharacterReciprocity) (hHK : HeckeLFunctionRoots) (hW : WeilDifferentialExists) (hFin : FunctionFieldDivisorFiniteness)
    (hB : TameCharacterCount) (hBS : ExistsLargeSepConstantExtension) (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback) (h1 : ArtinSchreierClassesFiniteTorsion) (h2 : OrderPHeckeCountBoundSep)
    (hR : UnramifiedClassesInSepConstExt) : HeckeCharacterHasGaloisCharacter :=
  heckeCharacterHasGaloisCharacter_of_counts_of_descent hId hRD hB hBS hSourceGaloisDataForLargePrimes (galoisCharacterDescentSubgroup_of_reciprocity (artinReciprocityCharacters_of_reciprocity hId hRD) hHK hW hFin)
    (artinSchreierCountModConst_holds_of hId hRD) h1 h2 hR

end FunctionFieldLFunctionRoots
end G
end PadicSections
