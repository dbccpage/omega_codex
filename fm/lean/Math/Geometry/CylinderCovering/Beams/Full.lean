import Geometry.CylinderCovering.Beams.Midsection
import Geometry.CylinderCovering.Beams.ExplicitTriangles
import Geometry.CylinderCovering.Beams.SectorGeometry
import Geometry.CylinderCovering.Beams.Core
import Geometry.CylinderCovering.Beams.NeighborhoodIntrinsic

namespace OAI

noncomputable section
namespace ShortenedBeam

theorem fullConstruction : FullStatement :=
  full_of_neighborhood neighborhoodAlternativeStatement

end ShortenedBeam

end

end OAI
