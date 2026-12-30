import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.StepsAndIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.NearIdentityAutomorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.IsometryFixesConstants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.EtaClosed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.IsometryFixesPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Visibility.Main

namespace AbsoluteGrothendieck.W80
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem isometryFixesDerivationKernel_holds : IsometryFixesDerivationKernel p := Ker.derivationKernelReduction_holds p (NearIdentityAutomorphisms.smallMoveExtendsNearIdentity_holds p) (Ker.ker_main p)
theorem closedFormWeightSeparation_holds : ClosedFormWeightSeparation p := Clo.closedFormSeparationReduction_holds p (w71_Ex p) (etaExistsUnique_holds₂ p) (classesOfPoint_holds₂ p)
theorem everyPointVisible_of_levelEtaRankOne (hT : TransportPreservesMultiplicity p) (hP : TransportsAndPairsExist p) (hS : NoUniversalUnramifiedNorm p) (hR : LevelEtaRankOne p) : EveryPointVisible p :=
  V.visibilityReduction_holds p (w71_Ex p) (etaExistsUnique_holds₂ p) (classesOfPoint_holds₂ p) hR (stepProperties_holds₅ p) (commutingEndomorphismKillsPoint_holds p)
    (Ps.ps_main p (w71_Ex p) (classesOfPoint_holds₂ p) hT hP (stepProperties_holds₅ p)) (I.i_main p (w71_Ex p) hS) (closedFormWeightSeparation_holds p)
    (Clo.isometryFixesPointReduction_holds p (classesOfPoint_holds₂ p) hR (closedFormWeightSeparation_holds p) (isometryFixesDerivationKernel_holds p))

end AbsoluteGrothendieck.W80
