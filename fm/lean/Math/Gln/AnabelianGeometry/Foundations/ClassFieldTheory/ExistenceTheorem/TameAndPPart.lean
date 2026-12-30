import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.WithArtinSchreierCount
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.ArtinSchreierDescent
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.DegreeOnePlace
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.ConstantExtensionCharacter
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.ConstantField
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.ConstantExtension
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.Main
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionalEquation.Part07

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem unramifiedClassesInSepConstExt_of_pull (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback) : UnramifiedClassesInSepConstExt :=
  unramifiedClassesInSepConstExt_of base_holds existsConstExtInConstClosure_holds cFGEt0L_holds constExtIsFunctionField_holds constExtDegreeOnePlace_holds (orderPHeckePullback_of_heckePullback hSourceGaloisDataForLargePrimes)
    cFGDesc_holds

theorem tameClassFieldExistence_of_heckeCharacterPullback (hId : BId) (hHK : HeckeLFunctionRoots) (hW : WeilDifferentialExists) (hFin : FunctionFieldDivisorFiniteness) (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback) :
    TameClassFieldExistence :=
  cFTame_holds_of hId reciprocity_holds₂ tameCharacterCount_holds
    (tameExistenceDescent_of6 cFDBigSL_holds hSourceGaloisDataForLargePrimes (galoisCharacterDescentSubgroup_of_reciprocity (artinReciprocityCharacters_of_reciprocity hId reciprocity_holds₂) hHK hW hFin))

theorem unramifiedPClassFieldExistence_of_orderPHeckeCountBound (hId : BId) (hHK : HeckeLFunctionRoots) (hW : WeilDifferentialExists) (hFin : FunctionFieldDivisorFiniteness) (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback)
    (h2 : OrderPHeckeCountBoundSep) : UnramifiedPClassFieldExistence :=
  unramifiedPClassFieldExistence_of_artinSchreierModConst (artinReciprocityCharacters_of_reciprocity hId reciprocity_holds₂) cFInjL_holds (artinSchreierCountModConst_holds_of hId reciprocity_holds₂)
    (pPartExistenceDescentModConst_of (orderPCharacterPullbackConstExt_of_sepCount p1_holds h2 (unramifiedClassesInSepConstExt_of_pull hSourceGaloisDataForLargePrimes)) unramifiedCharacterTransport_holds
      (galoisCharacterDescentSubgroup_of_reciprocity (artinReciprocityCharacters_of_reciprocity hId reciprocity_holds₂) hHK hW hFin)
      (cFPCut_of hSourceGaloisDataForLargePrimes cFCutDeg1_holds (cFCutOrd_holds_of hId)))

theorem heckeCharacterHasGaloisCharacter_of_pullback_of_count (hId : BId) (hHK : HeckeLFunctionRoots) (hW : WeilDifferentialExists) (hFin : FunctionFieldDivisorFiniteness) (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback)
    (h2 : OrderPHeckeCountBoundSep) : HeckeCharacterHasGaloisCharacter :=
  heckeCharacterHasGaloisCharacter_of_tame_unramified (tameClassFieldExistence_of_heckeCharacterPullback hId hHK hW hFin hSourceGaloisDataForLargePrimes) (unramifiedPClassFieldExistence_of_orderPHeckeCountBound hId hHK hW hFin hSourceGaloisDataForLargePrimes h2)

end FunctionFieldLFunctionRoots
end G
end PadicSections
