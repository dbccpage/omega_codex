import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.Gauss
import Gln.AnabelianGeometry.Foundations.LFunctions.LogarithmicDerivative.Congruence
import Gln.AnabelianGeometry.Foundations.LFunctions.LogarithmicDerivative.TraceCoefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.LogarithmicDerivative.ReverseCharpoly

namespace PadicSections

theorem logDerivativeLaws_holds : PadicSections.G.EulerProductAndPowerSums.LogDerivativeLaws := by
  intro R _
  refine ⟨fun Λ Λ' s s' h h' => ⟨PadicSections.G.PowerSeriesLogDerivative.logDerivative_mul₂ Λ Λ' s s' h h', fun n q hq =>
    PadicSections.G.PowerSeriesLogDerivative.dvd_factorial_mul_coeff_sub_of_lg h h' n q hq n le_rfl⟩, fun J _ _ M => ⟨?_, ?_⟩⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      Matrix.eval_charpolyRev]
  · rw [PadicSections.G.PowerSeriesLogDerivative.derivativeFun_eq_derivative, PadicSections.G.CharpolyRevLogDerivative.deriv_charpolyRev, mul_left_comm, PadicSections.G.CharpolyRevLogDerivative.X_trace]

end PadicSections
