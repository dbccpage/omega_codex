import Geometry.CylinderCovering.Radial.PairedActualDefinitions
import Geometry.CylinderCovering.Radial.CapVariantsDefinitions
import Geometry.CylinderCovering.Radial.SqrtRealizationDefinitions
import Geometry.CylinderCovering.Footprints.CertificatesDefinitions
import Geometry.CylinderCovering.Footprints.ConvergenceDefinitions
import Geometry.CylinderCovering.Physical.PhysicalFootprintsDefinitions
import Geometry.CylinderCovering.Barycentric.CoreDefinitions
import Geometry.CylinderCovering.Physical.CoordinateStatementDefinitions
import Geometry.CylinderCovering.Radial.OverlapDefinitions
import Geometry.CylinderCovering.Caps.CapsDefinitions
import Geometry.CylinderCovering.Radial.InducedFieldDefinitions

namespace OAI

namespace CylinderCovering
structure RadialVariantsCoreStatement : Prop where
  paired : RadialPairedSweep.PairedStatement
  actualPaired : RadialPairedSweep.ActualPairedStatement
  linearCubicFractional : RadialCapVariants.LCFStatement
  squareRoot : RadialSqrtCap.FullStatement
  overlapIdentities : RadialOverlap.IdentitiesStatement
  overlapBound : RadialOverlap.ComplementaryBoundStatement
  halfheightCoverage : HalfHeightCaps.CoverageStatement
  halfheightCompensation : HalfHeightCaps.CompensationStatement
  halfheightPhysicalCoverage : HalfHeightCaps.PhysicalCoverageStatement
  footprintCertificates : Footprints.LocalFootprintCertificates
  footprintShapes : Footprints.ShapeStatement
  footprintLimits : RadialFootprints.FootprintConvergenceStatement
  physicalFootprints : PhysicalFootprints.PhysicalStatement
  physicalCoordinates : RadialPhysical.PhysicalCoordinatesStatement
  barycentricCore : BarycentricCoreStatement
  inducedField : RadialInducedField.Statement
end CylinderCovering

end OAI
