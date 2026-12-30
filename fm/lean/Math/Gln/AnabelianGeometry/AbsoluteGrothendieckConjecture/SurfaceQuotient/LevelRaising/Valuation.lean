import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Grading
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.PowerSeriesIdeals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.GramMatrix.Valuation

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem up_val {h : ℕ} (x : padicIntMvPowerSeries p h) (hx : x ≠ 0) :
    ∃ (e : ℕ) (u : padicIntMvPowerSeries p h), x = (p : padicIntMvPowerSeries p h) ^ e * u ∧ ¬ (p : padicIntMvPowerSeries p h) ∣ u :=
  gr_val x hx

theorem up_cmp {h : ℕ} {e f : ℕ} {x w : padicIntMvPowerSeries p h} (hw : ¬ (p : padicIntMvPowerSeries p h) ∣ w)
    (he : (p : padicIntMvPowerSeries p h) ^ e * x = (p : padicIntMvPowerSeries p h) ^ f * w) : e ≤ f := by
  by_contra hlt
  obtain ⟨d, rfl⟩ : ∃ d, e = f + (d + 1) := ⟨e - f - 1, by omega⟩
  have hp : (p : padicIntMvPowerSeries p h) ≠ 0 := padicMvPowerSeries_prime_ne_zero
  rw [pow_add, mul_assoc] at he
  have := mul_left_cancel₀ (pow_ne_zero f hp) he
  exact hw ⟨(p : padicIntMvPowerSeries p h) ^ d * x, by rw [← this]; ring⟩

theorem up_ne {h : ℕ} {e : ℕ} {w : padicIntMvPowerSeries p h} (hw : ¬ (p : padicIntMvPowerSeries p h) ∣ w) :
    (p : padicIntMvPowerSeries p h) ^ e * w ≠ 0 := by
  have hp : (p : padicIntMvPowerSeries p h) ≠ 0 := padicMvPowerSeries_prime_ne_zero
  refine mul_ne_zero (pow_ne_zero e hp) fun h0 => hw ?_
  rw [h0]
  exact dvd_zero _

theorem up_th_add {h : ℕ} (a b : Fin h → ℤ_[p]) : th p (a + b) = th p a * th p b :=
  DeterminantFactorization.IntegralLogarithm₃.grp_add_eq_mul (p := p) a b

theorem up_th_neg {h : ℕ} (a : Fin h → ℤ_[p]) : th p a * th p (-a) = 1 := by
  rw [← up_th_add, add_neg_cancel]
  exact DeterminantFactorization.IntegralLogarithm₃.grp_zero_eq_one (p := p)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
