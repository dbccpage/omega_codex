import geometry.cylinder_covering.singular.ParameterRangeDefinitions
import geometry.cylinder_covering.singular.EdgeOneNormalizationDefinitions
import geometry.cylinder_covering.singular.BasicDefinitions
import geometry.cylinder_covering.singular.EdgeOneCoverDefinitions
import geometry.cylinder_covering.singular.EdgeOneResultsDefinitions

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
