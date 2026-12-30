import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PeriodMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.SymmetryMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.TwistGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.TransportInvariants

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem transportedAction_holds₂ : TransportedAction p := Tra.transportedActionReduction_holds p SenSplittingMarkedGroup.galoisDataGivesSenOperator_holds (SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds p)

theorem transportPreservesMultiplicity_of_eta (hEx : MarkedGroupDataExist p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hS : SecAuxiliaryStatement p) (hC : ClassesOfPoint p)
    (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) : TransportPreservesMultiplicity p := Tra.transportInvariantsOfInputs_holds p hEx hFun hO hS hC hH hN (transportedAction_holds₂ p)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne
end
