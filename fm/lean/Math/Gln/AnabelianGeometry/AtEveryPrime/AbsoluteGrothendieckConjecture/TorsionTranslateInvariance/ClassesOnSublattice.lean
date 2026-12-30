import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.ClassesOnSublattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.ThetaTheorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.SplittingTheorem


namespace AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem foxCalculusReduction_holds_atEveryPrime : FoxCalculusReductionAtEveryPrime p := Fox.foxCalculusReduction_of_sublattice_atEveryPrime p (Th.theta_main_atEveryPrime p) (Th.split_main_atEveryPrime p)

theorem kernelClassesInvariant_of_inputs_atEveryPrime (hE : GenusZeroDataExistAtEveryPrime p) (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hC : ClassesOfPointAtEveryPrime p) :
    KernelClassesInvariantAtEveryPrime p :=
  Iso.kernelClassesInvariant_of_iso_of_fox_atEveryPrime p hF hC (eigensection_iso_of_directSum p hF hI) (foxCalculusReduction_holds_atEveryPrime p hE hF hO hC (AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds_atEveryPrime p))

end AbsoluteGrothendieck.W72
