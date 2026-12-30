import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.VertexStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Main
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.TruncatedMagnusSeries
variable (p : ℕ) [Fact p.Prime]

theorem conditionDOfWAtCusps_holds : ConditionDOfWAtCusps p := conditionDOfWAtCusps_of_vertexTheorem p (AbsoluteGrothendieck.ProPTreeDecomposition.Top.graphOfGroupsVertexTheorem_holds p)

theorem conditionDGenusZero_holds : ConditionDGenusZero p := conditionDGenusZero_of_vertexTheorem p (AbsoluteGrothendieck.ProPTreeDecomposition.Top.graphOfGroupsVertexTheorem_holds p)

theorem eigenvectorLinearPartsSpan_holds : EigenvectorLinearPartsSpan p := eigenvectorLinearPartsSpan_of_vertexTheorem p (AbsoluteGrothendieck.ProPTreeDecomposition.Top.graphOfGroupsVertexTheorem_holds p)

end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
