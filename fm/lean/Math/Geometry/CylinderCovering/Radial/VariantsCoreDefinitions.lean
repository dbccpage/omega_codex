import geometry.cylinder_covering.radial.PairedActualDefinitions
import geometry.cylinder_covering.radial.CapVariantsDefinitions
import geometry.cylinder_covering.radial.SqrtRealizationDefinitions
import geometry.cylinder_covering.footprints.CertificatesDefinitions
import geometry.cylinder_covering.footprints.ConvergenceDefinitions
import geometry.cylinder_covering.physical.PhysicalFootprintsDefinitions
import geometry.cylinder_covering.barycentric.CoreDefinitions
import geometry.cylinder_covering.physical.CoordinateStatementDefinitions
import geometry.cylinder_covering.radial.OverlapDefinitions
import geometry.cylinder_covering.caps.CapsDefinitions
import geometry.cylinder_covering.radial.InducedFieldDefinitions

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
