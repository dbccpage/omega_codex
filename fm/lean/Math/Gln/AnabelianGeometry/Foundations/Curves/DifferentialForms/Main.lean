import Mathlib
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

theorem mOut_holds : GenericNonexactOutput :=
  genericNonexactOutput_of_residues formalKernelPerturbation_holds residueFormVanishing_holds residueFormNondegenerate_holds finiteExactPerturbations_holds sum_residues_eq_zero exists_residue_maps

theorem injectiveLociNonempty_holds : InjectiveLociNonempty := injectiveLociNonempty_of CBaseT_base generalReducedMember_holds

theorem oFin_of (hJ : PolynomialDescriptionOfConditions) : CommonReducedMember :=
  commonReducedMember_holds hJ generalReducedMember_holds (fun p k F _ _ _ hs => by
    haveI := hs.1
    exact (CBaseT_base k F hs.2.2.2.2).2.2.2.1)

end G
end PadicSections
