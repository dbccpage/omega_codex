import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RationalFunctionSubfield
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.ComparisonOfDefinitions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

namespace PadicSections
namespace K

theorem riemannRoch_algClosed : V.RiemannRochAlgClosed.{0} := riemannRoch_by_repartitions

end K
end PadicSections
