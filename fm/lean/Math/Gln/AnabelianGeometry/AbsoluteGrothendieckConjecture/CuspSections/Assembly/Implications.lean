import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.EmptyWordExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.CocycleProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.GenusZeroExtensions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.WordSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.LeibnizRule.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.LeibnizRule.CocycleProductRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Sections.Centralizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Sections.TwistedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Sections.CocycleTwist
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries
variable (p : ℕ) [Fact p.Prime]

theorem derivativeCommutesEquivariant_holds : DerivativeCommutesEquivariant p := MagnusLeibnizRule.leib_trans_of p (TruncatedDerivation.der_span p)
theorem cuspSections_basicProperties_holds : BasicProperties₂ p := MagnusLeibnizRule.leib_bas_of p (TruncatedDerivation.der_span p)
theorem derivativeLeibnizRule_holds : DerivativeLeibnizRule p := MagnusLeibnizRule.leib_leib_of p (TruncatedDerivation.der_span p)
theorem derivativeDiagonalisableLengthTwo_holds : DerivativeDiagonalisableLengthTwo p := derivativeDiagonalisableLengthTwo_of_basic p (cuspSections_basicProperties_holds p)
theorem vertexGroupPresentation_holds : VertexGroupPresentation p := vertexGroupPresentation_of_section_twist p (CuspSections₃.sectionAtConjugateCusp_holds p) (CuspSections₃.hypothesesPassToTwist_holds p)

theorem cuspSectionDerivativeProperty_of_weightOne (hA : TruncatedDerivationWeightOne p) (hLOG : LogarithmProperties p) (hONE : FirstReductionStatement p) (hEX : EX_Cut p) :
    CuspSectionDerivativeProperty p :=
  cuspSectionDerivativeProperty_of_diagonalisable p hA (CuspSections₃.sectionAtConjugateCusp_holds p) (CuspSections₃.sec_cen p) hLOG hONE (derivativeDiagonalisableLengthTwo_holds p) hEX (derivativeLeibnizRule_holds p) (cuspSections_basicProperties_holds p)

theorem eigenvectorLinearPartsSpan_of_derivativeProperty (hZ : GraphOfGroupsVertexTheorem p) (hPB : CuspSectionDerivativeProperty p) (hEX : EX_Cut p) : EigenvectorLinearPartsSpan p :=
  eigenvectorLinearPartsSpan_of_vertexSections p hZ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.cusp_group_conditions_imply p) (vertexGroupPresentation_holds p)
    (vertexSectionsTrivial_of_magnusImagesSpan p (vertexGroupPresentation_holds p) hPB (derivativeDiagonalisableLengthTwo_holds p) (TruncatedDerivation.homActsByPadicMatrix_holds p) (derivativeCommutesEquivariant_holds p) hEX (derivativeLeibnizRule_holds p)
      (cuspSections_basicProperties_holds p) (TruncatedDerivation.der_span p))
    (CuspSections₃.sec_cen p) hEX (derivativeLeibnizRule_holds p) (cuspSections_basicProperties_holds p)

theorem conditionDOfWAtCusps_of_linearPartsSpan (hGB : EigenvectorLinearPartsSpan p) (hEX : EX_Cut p) : ConditionDOfWAtCusps p :=
  conditionDOfWAtCusps_of_restriction p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup p)
    (top_ht_of p hGB (hodgeTate_of_eigenvector_span p) hEX)

end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
