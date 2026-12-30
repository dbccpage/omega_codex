import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeLemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace K

theorem deg_principal_eq_zero : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := principalDivisorDegreeZero_of_riemannRochLargeDegree PadicSections.V.CBaseT_base riemann_roch_large_degree

end K
end PadicSections
