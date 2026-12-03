import geometry.cylinder_covering.radial.VariantsCoreDefinitions
import geometry.cylinder_covering.radial.CapVariants
import geometry.cylinder_covering.radial.SqrtRealization
import geometry.cylinder_covering.radial.PairedActual
import geometry.cylinder_covering.footprints.Certificates
import geometry.cylinder_covering.footprints.Convergence
import geometry.cylinder_covering.physical.PhysicalFootprints
import geometry.cylinder_covering.physical.Coordinates
import geometry.cylinder_covering.barycentric.Core
import geometry.cylinder_covering.radial.Overlap
import geometry.cylinder_covering.caps.Caps
import geometry.cylinder_covering.radial.InducedField

namespace OAI

namespace CylinderCovering

theorem radialVariantsCore : RadialVariantsCoreStatement where
  paired := RadialPairedSweep.paired_radial_sweeps
  actualPaired := RadialPairedSweep.paired_actual_sweeps
  linearCubicFractional := RadialCapVariants.radial_cap_variants
  squareRoot := RadialSqrtCap.full_square_root_cap
  overlapIdentities := RadialOverlap.overlap_identities
  overlapBound := RadialOverlap.complementary_bound
  halfheightCoverage := HalfHeightCaps.halfheight_coverage
  halfheightCompensation := HalfHeightCaps.compensation
  halfheightPhysicalCoverage := HalfHeightCaps.halfheight_physical_coverage
  footprintCertificates := Footprints.localFootprintCertificates
  footprintShapes := Footprints.footprint_shapes
  footprintLimits := RadialFootprints.footprint_area_limits
  physicalFootprints := PhysicalFootprints.physical_footprints
  physicalCoordinates := RadialPhysical.physicalCoordinates_result
  barycentricCore := RadialCoordinates.barycentricCore
  inducedField := RadialInducedField.radial_induced_field

end CylinderCovering

end OAI
