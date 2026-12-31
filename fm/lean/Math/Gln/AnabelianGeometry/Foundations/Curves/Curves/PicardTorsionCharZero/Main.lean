import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.SubfieldModelStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.CountOverAlgebraicNumbers
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.CountableClosedSubfield
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.Descent
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.ConstantExtensionInjective
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.TorsionReduction.Surjectivity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness

namespace PadicSections
namespace K

theorem picZeroTorsionCardCharZero_holds : PicZeroTorsionCardCharZero :=
  picZeroTorsionCardCharZero_of_descentToSmallField RC0Grp_main picZeroPrimeTorsionUpperBound_holds RC0Low_main isFunField_of_finite_ratFunc (RC0Inj_main isFunField_of_finite_ratFunc)
    (RC0Desc_main RC0Sub_main)

theorem picZeroTorsionCountCharZero_holds₂ : PadicSections.Z.PicZeroTorsionCountCharZero := picZeroTorsionCardCharZero_holds

theorem picTorsionCard_of_card_finiteFieldClosure (hFb : PicZeroTorsionCardFiniteFieldClosure) : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite := by
  intro k F _ _ _ _ hs h g hg N hN hN0
  rcases hs with h0 | hf
  · exact picZeroTorsionCardCharZero_holds k F h g hg N hN hN0
  · exact hFb k F hf h g hg N hN hN0

end K
end PadicSections
