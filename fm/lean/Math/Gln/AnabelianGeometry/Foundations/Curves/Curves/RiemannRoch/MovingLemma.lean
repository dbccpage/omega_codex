import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemmaGeneral
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace K

theorem moving_lemma_curve : PadicSections.V.DivisorMovingLemma₂.{0} := divisorMovingLemma_of_riemannRochLargeDegree PadicSections.V.CBaseT_base riemann_roch_large_degree

end K
end PadicSections
