import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.Main
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂ AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R : ℕ}

def truncatedBinomialCoeffTwo (x : W0 R 4 → ℂ_[p]) : W0 R 4 → ℂ_[p] :=
  (1 / 2 : ℂ_[p]) • truncMul x x - (1 / 2 : ℂ_[p]) • truncMul x (truncMul x x) +
    (11 / 24 : ℂ_[p]) • truncMul x (truncMul x (truncMul x x))
def truncatedBinomialCoeffThree (x : W0 R 4 → ℂ_[p]) : W0 R 4 → ℂ_[p] :=
  (1 / 6 : ℂ_[p]) • truncMul x (truncMul x x) - (1 / 4 : ℂ_[p]) • truncMul x (truncMul x (truncMul x x))
def truncatedBinomialCoeffFour (x : W0 R 4 → ℂ_[p]) : W0 R 4 → ℂ_[p] := (1 / 24 : ℂ_[p]) • truncMul x (truncMul x (truncMul x x))
def truncatedBinomialPower (x : W0 R 4 → ℂ_[p]) (t : ℂ_[p]) : W0 R 4 → ℂ_[p] :=
  truncOne + t • lg p x + t ^ 2 • truncatedBinomialCoeffTwo p x + t ^ 3 • truncatedBinomialCoeffThree p x + t ^ 4 • truncatedBinomialCoeffFour p x

theorem word_pow_five_eq_zero (x : W0 R 4 → ℂ_[p]) (hx : x emptyWord = 0) :
    truncMul x (truncMul x (truncMul x (truncMul x x))) = 0 := by
  funext w
  have h := iterate_truncMul_apply_eq_zero_of_length_lt x hx 5 w (by have := w.2; omega)
  simpa [Function.iterate_succ_apply', truncMul_truncOne] using h

theorem one_add_mul_truncatedBinomialPower (x : W0 R 4 → ℂ_[p]) (hx : x emptyWord = 0) (t : ℂ_[p]) :
    truncMul (truncOne + x) (truncatedBinomialPower p x t) = truncatedBinomialPower p x (t + 1) := by
  have h5 := word_pow_five_eq_zero p x hx
  simp only [truncatedBinomialPower, lg, truncatedBinomialCoeffTwo, truncatedBinomialCoeffThree, truncatedBinomialCoeffFour, add_truncMul, truncOne_truncMul, truncMul_add, truncMul_sub, truncMul_smul,
    truncMul_truncOne, h5]
  module

theorem truncatedBinomialPower_zero (x : W0 R 4 → ℂ_[p]) : truncatedBinomialPower p x 0 = truncOne := by
  simp [truncatedBinomialPower]

theorem truncatedBinomialPower_finite_difference_eq_log (x : W0 R 4 → ℂ_[p]) (c : ℂ_[p]) :
    (1 / 12 : ℂ_[p]) • ((-25 : ℂ_[p]) • truncatedBinomialPower p x 0 + (48 : ℂ_[p]) • truncatedBinomialPower p x c
      + (-36 : ℂ_[p]) • truncatedBinomialPower p x (2 * c) + (16 : ℂ_[p]) • truncatedBinomialPower p x (3 * c)
      + (-3 : ℂ_[p]) • truncatedBinomialPower p x (4 * c)) = c • lg p x := by
  simp only [truncatedBinomialPower]
  module

variable {V : Type} [Group V] [TopologicalSpace V] {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem magnus_pow_eq_truncatedBinomialPower (hμ : IsMagnusSeries₂ p b μ) (z : V) (n : ℕ) :
    mu0 p μ 4 (z ^ n) = truncatedBinomialPower p (mu0 p μ 4 z - truncOne) (n : ℂ_[p]) := by
  induction n with
  | zero => rw [pow_zero, magnusTruncation_one p hμ, Nat.cast_zero, truncatedBinomialPower_zero]
  | succ n ih =>
    rw [pow_succ', magnusTruncation_mul p hμ, ih, Nat.cast_succ, ← one_add_mul_truncatedBinomialPower p _ (by
      simp [magnusTruncation_emptyWord p hμ, truncOne])]
    congr 1
    abel

theorem magnus_padicPow_eq_truncatedBinomialPower (hμ : IsMagnusSeries₂ p b μ) (e : Multiplicative ℤ_[p] →* V) (he : Continuous e)
    (c : ℤ_[p]) : mu0 p μ 4 (e (Multiplicative.ofAdd c)) =
      truncatedBinomialPower p (mu0 p μ 4 (e (Multiplicative.ofAdd 1)) - truncOne) (padicIntToComplexPadic p c) := by
  funext w
  have hF : Continuous fun c : ℤ_[p] => mu0 p μ 4 (e (Multiplicative.ofAdd c)) w :=
    (rankOneBaseCp p).ι_cont.comp ((hμ.1 w.1).comp (he.comp continuous_ofAdd))
  have hG : Continuous fun c : ℤ_[p] =>
      truncatedBinomialPower p (mu0 p μ 4 (e (Multiplicative.ofAdd 1)) - truncOne) (padicIntToComplexPadic p c) w := by
    have hι : Continuous fun c : ℤ_[p] => padicIntToComplexPadic p c := (rankOneBaseCp p).ι_cont
    simp only [truncatedBinomialPower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h := PadicInt.denseRange_natCast.equalizer hF hG (funext fun n => by
    simp only [Function.comp_apply]
    have hpow : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
      rw [← ofAdd_nsmul, nsmul_one]
    rw [hpow, map_pow, magnus_pow_eq_truncatedBinomialPower p hμ, show padicIntToComplexPadic p (n : ℤ_[p]) = (n : ℂ_[p]) from map_natCast _ n])
  exact congrFun h c

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
