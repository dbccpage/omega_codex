import geometry.cylinder_covering.rational.TetrahedronGeometry
import geometry.cylinder_covering.rational.UncenteredPotential
import geometry.cylinder_covering.rational.DictionaryFullDefinitions
import geometry.cylinder_covering.rational.DictionaryBridge
import geometry.cylinder_covering.rational.UncenteredThreshold
import geometry.cylinder_covering.rational.Product
import geometry.cylinder_covering.rational.LogarithmicPair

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
