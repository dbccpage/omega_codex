import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.RiemannRochForms

namespace PadicSections
namespace V

def RiemannRochForFormsOfCanonical : Prop := CurveBasicProperties.{0} → RiemannRochCanonical₂.{0} → Y.RiemannRochSerreDualityFormsAlgClosed.{0}

theorem riemannRochForFormsAlgClosureFp_of_algClosed (h : Y.RiemannRochSerreDualityFormsAlgClosed.{0}) : Y.RiemannRochSerreDualityFormsAlgClosureFp := by
  intro p _ k F _ _ _ g hk _ _ hF hg
  exact h k F g hk hF hg

theorem riemannRochForFormsCharZero_of_algClosed (h : Y.RiemannRochSerreDualityFormsAlgClosed.{0}) : Y.RiemannRochSerreDualityFormsCharZero := by
  intro k F _ _ _ g hk _ hF hg
  exact h k F g hk hF hg

end V
end PadicSections
