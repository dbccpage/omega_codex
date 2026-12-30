import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.SeparableStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.FromHeckePullback

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem heckeCharacterHasGaloisCharacter_of_counts_of_descent (hId : BId) (hRD : GaloisCharacterReciprocity) (hB : TameCharacterCount) (hBS : ExistsLargeSepConstantExtension)
    (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback) (hD : GaloisCharacterDescentSubgroup) (hBP : ArtinSchreierCountModConst) (h1 : ArtinSchreierClassesFiniteTorsion) (h2 : OrderPHeckeCountBoundSep)
    (hR : UnramifiedClassesInSepConstExt) : HeckeCharacterHasGaloisCharacter :=
  heckeCharacterHasGaloisCharacter_of_artinSchreierModConst hId hRD hB (tameExistenceDescent_of6 hBS hSourceGaloisDataForLargePrimes hD) hBP
    (pPartExistenceDescentModConst_of (orderPCharacterPullbackConstExt_of_sepCount h1 h2 hR) unramifiedCharacterTransport_holds hD
      (cFPCut_of hSourceGaloisDataForLargePrimes cFCutDeg1_holds (cFCutOrd_holds_of hId)))

end FunctionFieldLFunctionRoots
end G
end PadicSections
