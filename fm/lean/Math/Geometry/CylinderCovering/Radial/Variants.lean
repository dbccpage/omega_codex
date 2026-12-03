import Geometry.CylinderCovering.Radial.VariantsDefinitions
import Geometry.CylinderCovering.Radial.VariantsCore
import Geometry.CylinderCovering.Footprints.PhysicalConvergence
import Geometry.CylinderCovering.Physical.Finite
import Geometry.CylinderCovering.Barycentric.Finite
import Geometry.CylinderCovering.Caps.FiniteTheorem
import Geometry.CylinderCovering.Caps.FiniteShape
import Geometry.CylinderCovering.Caps.Geometry
import Geometry.CylinderCovering.Physical.Coverage
import Geometry.CylinderCovering.Footprints.QuadraticPhysicalFootprints
import Geometry.CylinderCovering.Footprints.Polygon

namespace OAI

namespace CylinderCovering

theorem radialVariants_proof : RadialVariantsStatement where
  core := radialVariantsCore
  physicalFootprintLimits := RadialFootprints.physical_footprint_area_limits
  physicalFinite := RadialPhysical.physical_finite
  barycentricFinite := RadialCoordinates.BarycentricFinite.finite_barycentric_sweeps
  halfheightFinite := HalfheightFinite.full_halfheight
  unitEdge := UnitEdgeFootprints.full_unit_edge

end CylinderCovering

end OAI
