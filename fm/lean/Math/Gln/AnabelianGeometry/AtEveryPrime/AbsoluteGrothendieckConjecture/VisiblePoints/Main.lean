import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.EtaClosed
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.IsometryFixesPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.ChangeOfVariables
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.IsometryFixesConstants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.StepsAndIndependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Visibility.Main


namespace AbsoluteGrothendieck.W80
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem isometryFixesDerivationKernel_holds_atEveryPrime : IsometryFixesDerivationKernelAtEveryPrime p := Ker.derivationKernelReduction_holds_atEveryPrime p (NearIdentityAutomorphisms.smallMoveExtendsNearIdentity_holds p) (Ker.ker_main_atEveryPrime p)

theorem closedFormWeightSeparation_holds_atEveryPrime : ClosedFormWeightSeparationAtEveryPrime p := Clo.closedFormSeparationReduction_holds_atEveryPrime p (w71_Ex_atEveryPrime p) (etaExistsUnique_holds₂ p) (classesOfPoint_holds₂_atEveryPrime p)

theorem everyPointVisible_of_levelEtaRankOne_atEveryPrime (hT : TransportPreservesMultiplicityAtEveryPrime p) (hP : TransportsAndPairsExistAtEveryPrime p) (hS : NoUniversalUnramifiedNormAtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) : EveryPointVisibleAtEveryPrime p :=
  V.visibilityReduction_holds_atEveryPrime p (w71_Ex_atEveryPrime p) (etaExistsUnique_holds₂ p) (classesOfPoint_holds₂_atEveryPrime p) hR (stepProperties_holds₅_atEveryPrime p) (commutingEndomorphismKillsPoint_holds_atEveryPrime p)
    (Ps.ps_main_atEveryPrime p (w71_Ex_atEveryPrime p) (classesOfPoint_holds₂_atEveryPrime p) hT hP (stepProperties_holds₅_atEveryPrime p)) (I.i_main_atEveryPrime p (w71_Ex_atEveryPrime p) hS) (closedFormWeightSeparation_holds_atEveryPrime p)
    (Clo.isometryFixesPointReduction_holds_atEveryPrime p (classesOfPoint_holds₂_atEveryPrime p) hR (closedFormWeightSeparation_holds_atEveryPrime p) (isometryFixesDerivationKernel_holds_atEveryPrime p))

end AbsoluteGrothendieck.W80
