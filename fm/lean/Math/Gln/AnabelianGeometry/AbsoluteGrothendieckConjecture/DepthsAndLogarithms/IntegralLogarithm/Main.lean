import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.ChainRule
namespace AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

theorem integralLogarithm_lemma2 {h : ℕ} (f : MvPowerSeries (Fin h) ℚ_[p]) :
    formalLogarithm p f = (PowerSeries.log ℚ_[p]).subst (f - 1) := by
  unfold formalLogarithm
  congr 1
  ext n
  simp [PowerSeries.coeff_log]

theorem lm_deriv_log_mul :
    CompatibilityTheory.PowerSeries.derivative ℚ_[p] (PowerSeries.log ℚ_[p]) * (1 + PowerSeries.X) = 1 := by
  rw [CompatibilityTheory.PowerSeries.deriv_log]
  ext n
  rw [mul_add, mul_one, map_add]
  rcases n with _ | k
  · simp
  · rw [PowerSeries.coeff_succ_mul_X]
    simp [pow_succ]

theorem integralLogarithm_lemma1 {h : ℕ} {f : MvPowerSeries (Fin h) ℚ_[p]}
    (hf : constantCoeff f = 1) : constantCoeff (formalLogarithm p f) = 0 := by
  rw [integralLogarithm_lemma2]
  exact PowerSeries.constantCoeff_subst_eq_zero (by simp [hf]) _ PowerSeries.constantCoeff_log

theorem integralLogarithm_lemma3 {h : ℕ} {f : MvPowerSeries (Fin h) ℚ_[p]}
    (hf : constantCoeff f = 1) (i : Fin h) :
    f * pderiv (R := ℚ_[p]) i (formalLogarithm p f) = pderiv (R := ℚ_[p]) i f := by
  have ha : constantCoeff (f - 1) = 0 := by simp [hf]
  have hs : PowerSeries.HasSubst (f - 1) := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have key : (CompatibilityTheory.PowerSeries.derivative ℚ_[p] (PowerSeries.log ℚ_[p])).subst (f - 1) * f = 1 := by
    have := congrArg (PowerSeries.substAlgHom hs) (lm_deriv_log_mul p)
    rw [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs] at this
    simpa using this
  rw [integralLogarithm_lemma2, lm_pderiv_subst ha, map_sub, pderiv_one, sub_zero, ← mul_assoc, mul_comm f,
    key, one_mul]

theorem lm_main : LM_Cut p := by
  intro h f g hf hg
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hu : IsUnit (f * g) := by
    rw [isUnit_iff_constantCoeff, hfg]; exact isUnit_one
  rw [← sub_eq_zero]
  apply pderiv.ext (R := ℚ_[p])
  · intro i
    rw [map_zero]
    apply hu.mul_right_eq_zero.mp
    have e1 := integralLogarithm_lemma3 p hfg i
    have e2 := integralLogarithm_lemma3 p hf i
    have e3 := integralLogarithm_lemma3 p hg i
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1
    rw [map_sub, map_add, mul_sub, mul_add, e1]
    linear_combination (-g) * e2 - f * e3
  · simp [integralLogarithm_lemma1 p hf, integralLogarithm_lemma1 p hg, integralLogarithm_lemma1 p hfg]

end AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
