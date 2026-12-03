import Geometry.CylinderCovering.Rational.TetrahedronGeometry
import Geometry.CylinderCovering.Rational.UncenteredPotential
import Geometry.CylinderCovering.Rational.DictionaryFullDefinitions
import Geometry.CylinderCovering.Rational.DictionaryBridge
import Geometry.CylinderCovering.Rational.UncenteredThreshold
import Geometry.CylinderCovering.Rational.Product
import Geometry.CylinderCovering.Rational.LogarithmicPair

namespace OAI

noncomputable section
namespace RationalDictionary

theorem geometry_and_realizations : GeometryAndRealizationsStatement :=
  ⟨coordinate_cost_dictionary, RationalSimilarity.uncenteredTetrahedron_geometry,
    uncentered_stream, uncentered_threshold, uncentered_paired_coverage,
    SlopeRational.product_realization, logarithmic_realization⟩

end RationalDictionary

end

end OAI
