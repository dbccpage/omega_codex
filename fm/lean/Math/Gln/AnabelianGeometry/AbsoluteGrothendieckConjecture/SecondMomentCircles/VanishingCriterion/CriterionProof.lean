import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.VanishingCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.RootsOfUnity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.DigitsAndCells
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.ShiftedPolynomials

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem padic_norm_prime_zpow (z : ℤ) : ‖(p : ℚ_[p]) ^ z‖ = (p : ℝ) ^ (-z) := by
  first | exact padicNormE.norm_p_zpow z | exact Padic.norm_p_zpow z

theorem padic_norm_prime_pow (n : ℕ) : ‖(p : ℚ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
  rw [← zpow_natCast, padic_norm_prime_zpow]

theorem padicIntToPadicComplex_injective : Function.Injective (padicIntToPadicComplex₄ (p := p)) := fun a b h =>
  Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective h)

section char
variable (e : ℚ_[p] → ℂ_[p]) (he : IsAddCharWithIntegerKernel p e)
include he

theorem padicCharacter_zero : e 0 = 1 := (he.2 0).2 (by simp)

theorem padicCharacter_natCast_mul (k : ℕ) (x : ℚ_[p]) : e (k * x) = e x ^ k := by
  induction k with
  | zero => simp [padicCharacter_zero e he]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, he.1, ih, pow_succ]

theorem e_char (M : ℕ) (y : ℤ_[p]) :
    e ((y : ℚ_[p]) / (p : ℚ_[p]) ^ M) = e (((p : ℚ_[p]) ^ M)⁻¹) ^ (padicDigits M y) := by
  have hsplit : (y : ℚ_[p]) / (p : ℚ_[p]) ^ M = (padicDigits M y : ℚ_[p]) * ((p : ℚ_[p]) ^ M)⁻¹ +
      (((y - (padicDigits M y : ℤ_[p]) : ℤ_[p])) : ℚ_[p]) / (p : ℚ_[p]) ^ M := by
    push_cast; ring
  have hn : ‖(((y - (padicDigits M y : ℤ_[p]) : ℤ_[p])) : ℚ_[p]) / (p : ℚ_[p]) ^ M‖ ≤ 1 := by
    rw [norm_div, padic_norm_prime_pow, ← PadicInt.norm_def]
    rw [div_le_one (zpow_pos (by exact_mod_cast hp.out.pos) _)]
    exact norm_sub_padicDigits_le M y
  rw [hsplit, he.1, padicCharacter_natCast_mul e he, (he.2 _).2 hn, mul_one]

theorem e_h0 : e (((p : ℚ_[p]) ^ 0)⁻¹) = 1 := by
  rw [pow_zero, inv_one]; exact (he.2 1).2 (by simp)

theorem e_hs (M : ℕ) : e (((p : ℚ_[p]) ^ (M + 1))⁻¹) ^ p = e (((p : ℚ_[p]) ^ M)⁻¹) := by
  rw [← padicCharacter_natCast_mul e he]
  congr 1
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [pow_succ]; field_simp

theorem e_h1 : e (((p : ℚ_[p]) ^ 1)⁻¹) ≠ 1 := by
  intro h
  have := (he.2 _).1 h
  rw [pow_one, norm_inv, Padic.norm_p, inv_inv] at this
  have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  linarith

end char

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
