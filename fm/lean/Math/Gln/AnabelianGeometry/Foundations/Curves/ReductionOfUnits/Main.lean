import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.FromSinglePole
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.SinglePoleStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.SinglePole
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.Splitting
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.PoleBound
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.ExactPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.Main

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

theorem singlePoleReductionBound_holds : SinglePoleReductionBound := singlePoleReductionBound_of_poleDegree poleDegreeEqFieldDegree_holds

theorem reductionOfUnits_and_principal_of_riemannRoch (hR : RiemannRochAlgClosed.{0}) : Api_RedUnit5G.{0} ∧ ReductionKeepsPrincipal.{0} :=
  reductionOfUnits_and_principal_of_singlePole (singlePoleUnitReduction_of_bound_of_exists hR singlePoleReductionBound_holds (exactPoleOrderExists_of_singlePoleBound finrank_reductionSpan_eq hR singlePoleReductionBound_holds))
    unitSplitting_holds

theorem unitDivisorReduction_of_riemannRoch (hR : RiemannRochAlgClosed.{0}) : Api_RedUnit5G.{0} := (reductionOfUnits_and_principal_of_riemannRoch hR).1

theorem reductionKeepsPrincipal_of_riemannRoch₂ (hR : RiemannRochAlgClosed.{0}) : ReductionKeepsPrincipal.{0} := (reductionOfUnits_and_principal_of_riemannRoch hR).2

end K
end G
end PadicSections
