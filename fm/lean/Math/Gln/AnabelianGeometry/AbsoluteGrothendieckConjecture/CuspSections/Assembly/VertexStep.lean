import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Implications
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.Main
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries
variable (p : ℕ) [Fact p.Prime]

theorem hypothesisOnFreeGroup_holds : FirstReductionStatement p := TruncatedLogarithm₂.log_one p

theorem cuspSectionDerivativeProperty_holds : CuspSectionDerivativeProperty p :=
  cuspSectionDerivativeProperty_of_weightOne p (TruncatedAlgebraDerivation.truncated_derivation_weight_one p) (TruncatedLogarithm₂.log_log p) (hypothesisOnFreeGroup_holds p) (TruncatedDerivation.der_ex p)

theorem vertexSectionsTrivial_holds : VertexSectionsTrivial p :=
  vertexSectionsTrivial_of_magnusImagesSpan p (vertexGroupPresentation_holds p) (cuspSectionDerivativeProperty_holds p) (derivativeDiagonalisableLengthTwo_holds p) (TruncatedDerivation.homActsByPadicMatrix_holds p) (derivativeCommutesEquivariant_holds p) (TruncatedDerivation.der_ex p)
    (derivativeLeibnizRule_holds p) (cuspSections_basicProperties_holds p) (TruncatedDerivation.der_span p)

theorem eigenvectorLinearPartsSpan_of_vertexTheorem (hZ : GraphOfGroupsVertexTheorem p) : EigenvectorLinearPartsSpan p := eigenvectorLinearPartsSpan_of_derivativeProperty p hZ (cuspSectionDerivativeProperty_holds p) (TruncatedDerivation.der_ex p)

theorem conditionDOfWAtCusps_of_vertexTheorem (hZ : GraphOfGroupsVertexTheorem p) : ConditionDOfWAtCusps p := conditionDOfWAtCusps_of_linearPartsSpan p (eigenvectorLinearPartsSpan_of_vertexTheorem p hZ) (TruncatedDerivation.der_ex p)

theorem conditionDGenusZero_of_vertexTheorem (hZ : GraphOfGroupsVertexTheorem p) : ConditionDGenusZero p :=
  top_d0_of p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.genus_zero_weights_zero_one p) (conditionDOfWAtCusps_of_vertexTheorem p hZ)

end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
