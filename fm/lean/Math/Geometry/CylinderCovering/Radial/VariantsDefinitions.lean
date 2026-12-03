import Geometry.CylinderCovering.Radial.VariantsCoreDefinitions
import Geometry.CylinderCovering.Footprints.PhysicalConvergenceDefinitions
import Geometry.CylinderCovering.Physical.FiniteDefinitions
import Geometry.CylinderCovering.Barycentric.FiniteDefinitions
import Geometry.CylinderCovering.Caps.FiniteDefinitions
import Geometry.CylinderCovering.Physical.PairedDefinitions

namespace OAI

namespace CylinderCovering
structure RadialVariantsStatement : Prop where
  core : RadialVariantsCoreStatement
  physicalFootprintLimits : RadialFootprints.PhysicalFootprintConvergenceStatement
  physicalFinite : RadialPhysical.PhysicalFiniteStatement
  barycentricFinite : RadialCoordinates.BarycentricFinite.Statement
  halfheightFinite : HalfheightFinite.Statement
  unitEdge : UnitEdgeFootprints.FullStatement
end CylinderCovering

end OAI
