import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.DegreeThreeEquations
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R N : ℕ}

def log_l1 (x : W0 R N → ℂ_[p]) : W0 R N → ℂ_[p] :=
  x - (1 / 2 : ℂ_[p]) • truncMul x x + (1 / 3 : ℂ_[p]) • truncMul x (truncMul x x)
def log_l2 (x : W0 R N → ℂ_[p]) : W0 R N → ℂ_[p] :=
  (1 / 2 : ℂ_[p]) • truncMul x x - (1 / 2 : ℂ_[p]) • truncMul x (truncMul x x)
def log_l3 (x : W0 R N → ℂ_[p]) : W0 R N → ℂ_[p] := (1 / 6 : ℂ_[p]) • truncMul x (truncMul x x)
def log_P (x : W0 R N → ℂ_[p]) (t : ℂ_[p]) : W0 R N → ℂ_[p] :=
  truncOne + t • log_l1 p x + t ^ 2 • log_l2 p x + t ^ 3 • log_l3 p x

theorem log_x4 (hN : N ≤ 3) (x : W0 R N → ℂ_[p]) (hx : x emptyWord = 0) :
    truncMul x (truncMul x (truncMul x x)) = 0 := by
  funext w
  have h := iterate_truncMul_apply_eq_zero_of_length_lt x hx 4 w (by have := w.2; omega)
  simpa [Function.iterate_succ_apply', truncMul_truncOne] using h

theorem log_P_succ (hN : N ≤ 3) (x : W0 R N → ℂ_[p]) (hx : x emptyWord = 0) (t : ℂ_[p]) :
    truncMul (truncOne + x) (log_P p x t) = log_P p x (t + 1) := by
  have h4 := log_x4 p hN x hx
  simp only [log_P, log_l1, log_l2, log_l3, add_truncMul, truncOne_truncMul, truncMul_add, truncMul_sub, truncMul_smul,
    truncMul_truncOne, h4]
  module

theorem log_P_zero (x : W0 R N → ℂ_[p]) : log_P p x 0 = truncOne := by
  simp [log_P]

theorem log_P_comb (x : W0 R N → ℂ_[p]) (c : ℂ_[p]) :
    (1 / 6 : ℂ_[p]) • ((-11 : ℂ_[p]) • log_P p x 0 + (18 : ℂ_[p]) • log_P p x c
      + (-9 : ℂ_[p]) • log_P p x (2 * c) + (2 : ℂ_[p]) • log_P p x (3 * c)) = c • log_l1 p x := by
  simp only [log_P]
  module

variable {V : Type} [Group V] [TopologicalSpace V] {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem log_pow (hμ : IsMagnusSeries₂ p b μ) (hN : N ≤ 3) (z : V) (n : ℕ) :
    mu0 p μ N (z ^ n) = log_P p (mu0 p μ N z - truncOne) (n : ℂ_[p]) := by
  induction n with
  | zero => rw [pow_zero, magnusTruncation_one p hμ, Nat.cast_zero, log_P_zero]
  | succ n ih =>
    rw [pow_succ', magnusTruncation_mul p hμ, ih, Nat.cast_succ, ← log_P_succ p hN _ (by
      simp [magnusTruncation_emptyWord p hμ, truncOne])]
    congr 1
    abel

theorem log_exp (hμ : IsMagnusSeries₂ p b μ) (hN : N ≤ 3) (e : Multiplicative ℤ_[p] →* V) (he : Continuous e)
    (c : ℤ_[p]) : mu0 p μ N (e (Multiplicative.ofAdd c)) =
      log_P p (mu0 p μ N (e (Multiplicative.ofAdd 1)) - truncOne) (padicIntToComplexPadic p c) := by
  funext w
  have hF : Continuous fun c : ℤ_[p] => mu0 p μ N (e (Multiplicative.ofAdd c)) w :=
    (rankOneBaseCp p).ι_cont.comp ((hμ.1 w.1).comp (he.comp continuous_ofAdd))
  have hι : Continuous fun c : ℤ_[p] => padicIntToComplexPadic p c := (rankOneBaseCp p).ι_cont
  have hG : Continuous fun c : ℤ_[p] =>
      log_P p (mu0 p μ N (e (Multiplicative.ofAdd 1)) - truncOne) (padicIntToComplexPadic p c) w := by
    simp only [log_P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h := PadicInt.denseRange_natCast.equalizer hF hG (funext fun n => by
    simp only [Function.comp_apply]
    have hpow : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
      rw [← ofAdd_nsmul, nsmul_one]
    rw [hpow, map_pow, log_pow p hμ hN, show padicIntToComplexPadic p (n : ℤ_[p]) = (n : ℂ_[p]) from map_natCast _ n])
  exact congrFun h c

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
