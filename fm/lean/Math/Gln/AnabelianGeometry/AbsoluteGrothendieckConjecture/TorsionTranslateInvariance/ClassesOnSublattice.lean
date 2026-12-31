import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.ThetaTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.SplittingTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.DirectSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.Isomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.Generation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator

namespace AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem foxCalculusReduction_holds : FoxCalculusReduction p := Fox.foxCalculusReduction_of_sublattice p (Th.theta_main p) (Th.split_main p)

theorem eigensection_iso_of_directSum (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) : Iso_Cut p :=
  Iso.iso_main p hF (Iso.dir_main p hF (Mult.gen_main p hF hI))

theorem kernelClassesInvariant_of_inputs (hE : GenusZeroDataExist p) (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hC : ClassesOfPoint p) :
    KernelClassesInvariant p :=
  Iso.kernelClassesInvariant_of_iso_of_fox p hF hC (eigensection_iso_of_directSum p hF hI) (foxCalculusReduction_holds p hE hF hO hC (AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds p))

end AbsoluteGrothendieck.W72
