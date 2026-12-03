import geometry.cylinder_covering.beams.Midsection
import geometry.cylinder_covering.beams.ExplicitTriangles
import geometry.cylinder_covering.beams.SectorGeometry
import geometry.cylinder_covering.beams.Core
import geometry.cylinder_covering.beams.NeighborhoodIntrinsic

namespace OAI

noncomputable section
namespace ShortenedBeam

theorem fullConstruction : FullStatement :=
  full_of_neighborhood neighborhoodAlternativeStatement

end ShortenedBeam

end

end OAI
