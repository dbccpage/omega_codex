import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.FrobeniusCongruence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.Coefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.LogarithmExpansion
namespace AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

theorem flog_one_eq_zero {h : ℕ} : formalLogarithm p (1 : MvPowerSeries (Fin h) ℚ_[p]) = 0 := by
  have := lm_main p h 1 1 (by simp) (by simp)
  rw [mul_one] at this
  simpa using this

theorem flog_pow_eq_smul {h : ℕ} (F : MvPowerSeries (Fin h) ℚ_[p]) (hF : constantCoeff F = 1)
    (n : ℕ) : formalLogarithm p (F ^ n) = (n : ℚ_[p]) • formalLogarithm p F := by
  induction n with
  | zero => simp [flog_one_eq_zero]
  | succ n ih =>
    rw [pow_succ, lm_main p h _ _ (by simp [hF]) hF, ih]
    push_cast
    rw [add_smul, one_smul]

theorem formalLogarithmIntegrality_holds : FormalLogarithmIntegrality p := by
  intro _ h f hf
  obtain ⟨g, hg0, hfr⟩ := subst_frobenius_eq_pow_mul_one_add_prime_mul p f hf
  choose c hc using exists_succ_mul_eq_prime_pow p
  have hsg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0
  refine ⟨(PowerSeries.mk fun n => if n = 0 then (0 : ℤ_[p]) else (-1) ^ n * c (n - 1)).subst g,
    ?_⟩
  have hF : constantCoeff (f.map (PadicInt.Coe.ringHom (p := p))) = 1 := by simp [hf]
  have hG : constantCoeff (g.map (PadicInt.Coe.ringHom (p := p))) = 0 := by simp [hg0]
  have hfr' : frob p (f.map PadicInt.Coe.ringHom) = (f.map PadicInt.Coe.ringHom) ^ p *
      (1 + (p : MvPowerSeries (Fin h) ℚ_[p]) * g.map PadicInt.Coe.ringHom) := by
    rw [← map_subst_eq_frobenius_map, hfr, map_mul, map_pow, map_add, map_one, map_mul, map_natCast]
  rw [PowerSeries.map_subst hsg, hfr', lm_main p h _ _ (by simp [hF]) (by simp [hG]),
    flog_pow_eq_smul p _ hF, flog_one_add_eq_neg_smul_subst p c hc _ hG]
  abel

end AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
