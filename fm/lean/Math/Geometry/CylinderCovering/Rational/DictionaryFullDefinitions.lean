import geometry.cylinder_covering.rational.TetrahedronGeometryDefinitions
import geometry.cylinder_covering.rational.UncenteredPotentialDefinitions
import geometry.cylinder_covering.rational.DictionaryStatementDefinitions
import geometry.cylinder_covering.rational.UncenteredThresholdDefinitions
import geometry.cylinder_covering.rational.ProductDefinitions
import geometry.cylinder_covering.rational.LogarithmicStatementDefinitions

namespace OAI

noncomputable section
namespace RationalDictionary

def GeometryAndRealizationsStatement : Prop :=
  CoordinateCostStatement ∧
  RationalSimilarity.UncenteredTetrahedronGeometryStatement ∧
  UncenteredStreamStatement ∧
  UncenteredThresholdStatement ∧
  UncenteredCoverageStatement ∧
  SlopeRational.ProductRealizationStatement ∧
  LogarithmicStatement

end RationalDictionary

end

end OAI
