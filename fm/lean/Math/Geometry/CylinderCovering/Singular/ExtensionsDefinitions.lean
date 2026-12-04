import Geometry.CylinderCovering.Singular.ParameterRangeDefinitions
import Geometry.CylinderCovering.Singular.EdgeOneNormalizationDefinitions
import Geometry.CylinderCovering.Singular.BasicDefinitions
import Geometry.CylinderCovering.Singular.EdgeOneCoverDefinitions
import Geometry.CylinderCovering.Singular.EdgeOneResultsDefinitions

namespace OAI

namespace CylinderCovering

def SingularExtensionsStatement : Prop :=
  FlexibleSingular.OrthogonalStatement ∧
  SingularEdgeOneCover.FlexibleStatement ∧
  SingularEdgeOneCover.ExactStatement ∧
  SingularEdgeOneCover.AlternativeStatement ∧
  SingularEdgeOneCover.CostStatement ∧
  SingularEdgeOneCover.AlternativeCostStatement ∧
  SingularEdgeOne.DictionaryStatement ∧
  SingularEdgeOneCover.NormalizationStatement ∧
  SingularParameterRange.Statement

end CylinderCovering

end OAI
