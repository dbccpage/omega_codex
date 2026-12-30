import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Perturbation
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Residue
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Rank
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.GeneralPerturbation
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.BaseCase
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Perturbation
import Gln.AnabelianGeometry.Foundations.Curves.Residues.Main
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Rank
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.GeneralFunction
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.ReducedDivisorExistence
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.GeneralReducedMember

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem sa_mOut_holds : GenericPerturbationExists :=
  SaMOut_of perturbationKernelCoefficients_holds residueFormVanishes_holds existsNondegenerateResidueForm_holds finitelyManyBadPerturbations_holds sum_residues_eq_zero exists_residue_maps

theorem goodDivisorSetsNonempty_holds : GoodDivisorSetsNonempty := goodDivisorSetsNonempty_of CBaseT_base generalReducedMember_holds

theorem sa_oFin_of (hJ : PolynomialDescriptionOfConditions) : CommonReducedMemberExists :=
  commonReducedMemberExists_holds hJ generalReducedMember_holds (fun p k F _ _ _ hs => by
    haveI := hs.1
    exact (CBaseT_base k F hs.2.2.2.2).2.2.2.1)

end G
end PadicSections
