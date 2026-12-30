import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.ValueAtCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.InverseContinuity
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem integralLogarithm_rules_holds : IntegralLogarithmRules p := fun hp h =>
  ⟨fun c hc => exists_isIntegralLogarithm c hc, fun _ _ _ h1 h2 => isIntegralLogarithm_unique h1 h2,
    fun _ _ _ _ hc hc' h1 h2 => isIntegralLogarithm_mul hc hc' h1 h2, fun z => isIntegralLogarithm_grp z,
    fun _ y _ _ hc h1 => isIntegralLogarithm_push y hc h1, fun ν hν => isIntegralLogarithm_surjective ν hν,
    fun _ _ _ hc hc' hl h1 h2 => isIntegralLogarithm_injective hc hc' hl h1 h2,
    fun _ _ _ hc h1 hξ => ev_isIntegralLogarithm_eq hp hc h1 hξ,
    fun _ _ _ _ _ h1 h2 => ⟨fun hc => integralCoeffContinuousOn_integralLogarithm h1 h2 hc, fun h0 hν => integralCoeffContinuousOn_of_integralLogarithm h1 h2 h0 hν⟩⟩

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
