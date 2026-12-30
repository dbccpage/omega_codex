import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Implications
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Sections.TwistedAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Assembly.EmptyWordExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LengthTwoTensors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LetterCoefficient
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Assembly.CocycleProduct


namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries
variable (p : ℕ) [Fact p.Prime]

theorem derivativeDiagonalisableLengthTwo_holds_atEveryPrime : DerivativeDiagonalisableLengthTwoAtEveryPrime p := derivativeDiagonalisableLengthTwo_of_basic_atEveryPrime p (cuspSections_basicProperties_holds p)

theorem vertexGroupPresentation_holds_atEveryPrime : VertexGroupPresentationAtEveryPrime p := vertexGroupPresentation_of_section_twist_atEveryPrime p (CuspSections₃.sectionAtConjugateCusp_holds p) (CuspSections₃.hypothesesPassToTwist_holds_atEveryPrime p)

theorem cuspSectionDerivativeProperty_of_weightOne_atEveryPrime (hA : TruncatedDerivationWeightOne p) (hLOG : LogarithmPropertiesAtEveryPrime p) (hONE : FirstReductionStatementAtEveryPrime p) (hEX : EX_Cut_atEveryPrime p) :
    CuspSectionDerivativePropertyAtEveryPrime p :=
  cuspSectionDerivativeProperty_of_diagonalisable_atEveryPrime p hA (CuspSections₃.sectionAtConjugateCusp_holds p) (CuspSections₃.sec_cen p) hLOG hONE (derivativeDiagonalisableLengthTwo_holds_atEveryPrime p) hEX (derivativeLeibnizRule_holds p) (cuspSections_basicProperties_holds p)

theorem eigenvectorLinearPartsSpan_of_derivativeProperty_atEveryPrime (hZ : GraphOfGroupsVertexTheoremAtEveryPrime p) (hPB : CuspSectionDerivativePropertyAtEveryPrime p) (hEX : EX_Cut_atEveryPrime p) : EigenvectorLinearPartsSpanAtEveryPrime p :=
  eigenvectorLinearPartsSpan_of_vertexSections_atEveryPrime p hZ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.cusp_group_conditions_imply_atEveryPrime p) (vertexGroupPresentation_holds_atEveryPrime p)
    (vertexSectionsTrivial_of_magnusImagesSpan_atEveryPrime p (vertexGroupPresentation_holds_atEveryPrime p) hPB (derivativeDiagonalisableLengthTwo_holds_atEveryPrime p) (TruncatedDerivation.homActsByPadicMatrix_holds p) (derivativeCommutesEquivariant_holds p) hEX (derivativeLeibnizRule_holds p)
      (cuspSections_basicProperties_holds p) (TruncatedDerivation.der_span p))
    (CuspSections₃.sec_cen p) hEX (derivativeLeibnizRule_holds p) (cuspSections_basicProperties_holds p)

theorem conditionDOfWAtCusps_of_linearPartsSpan_atEveryPrime (hGB : EigenvectorLinearPartsSpanAtEveryPrime p) (hEX : EX_Cut_atEveryPrime p) : ConditionDOfWAtCuspsAtEveryPrime p :=
  conditionDOfWAtCusps_of_restriction_atEveryPrime p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup_atEveryPrime p)
    (top_ht_of_atEveryPrime p hGB (hodgeTate_of_eigenvector_span_atEveryPrime p) hEX)

end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
