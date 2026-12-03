import Geometry.CylinderCovering.Rational.TetrahedronGeometryDefinitions
import Geometry.CylinderCovering.Rational.UncenteredPotentialDefinitions
import Geometry.CylinderCovering.Rational.DictionaryStatementDefinitions
import Geometry.CylinderCovering.Rational.UncenteredThresholdDefinitions
import Geometry.CylinderCovering.Rational.ProductDefinitions
import Geometry.CylinderCovering.Rational.LogarithmicStatementDefinitions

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
