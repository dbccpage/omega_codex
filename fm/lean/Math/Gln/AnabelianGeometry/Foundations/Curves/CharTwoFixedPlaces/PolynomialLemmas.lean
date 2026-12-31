import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial

noncomputable section

namespace PadicSections
namespace G
namespace KloostermanPolynomialReduction

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem exists_pow_mul_pow_eq_aeval_add_aeval_mul (N : ℕ) (c : k) (z y : Y) (hz0 : z ≠ 0)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N) (n : ℕ) :
    ∃ A B : k[X], z ^ (N * n) * y ^ n = aeval z A + aeval z B * y := by
  have hy2 : z ^ N * y ^ 2 = z ^ (2 * N) + algebraMap k Y c ^ N - z ^ N * y := by
    have e : z ^ N * (algebraMap k Y c / z) ^ N = algebraMap k Y c ^ N := by
      rw [← mul_pow, mul_div_cancel₀ _ hz0]
    have e2 : y ^ 2 = z ^ N + (algebraMap k Y c / z) ^ N - y := by rw [← hrel]; ring
    rw [e2, mul_sub, mul_add, e]; ring
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    obtain ⟨A, B, h⟩ := ih
    refine ⟨B * (X ^ (2 * N) + C (c ^ N)), X ^ N * A - X ^ N * B, ?_⟩
    simp only [map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C]
    linear_combination (z ^ N * y) * h + aeval z B * hy2

theorem lev (N : ℕ) (c : k) (z y : Y) (hz0 : z ≠ 0)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N) (Q : k[X][X]) :
    ∃ (M : ℕ) (A B : k[X]), z ^ M * BivariateAeval z y Q = aeval z A + aeval z B * y := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨M1, A1, B1, h1⟩ := hP
    obtain ⟨M2, A2, B2, h2⟩ := hQ
    refine ⟨M1 + M2, X ^ M2 * A1 + X ^ M1 * A2, X ^ M2 * B1 + X ^ M1 * B2, ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, pow_add]
    linear_combination z ^ M2 * h1 + z ^ M1 * h2
  | monomial n g =>
    obtain ⟨A, B, h⟩ := exists_pow_mul_pow_eq_aeval_add_aeval_mul N c z y hz0 hrel n
    refine ⟨N * n, g * A, g * B, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, bivariateAeval_X, bivariateAeval_C]
    simp only [map_mul]
    linear_combination aeval z g * h

theorem pad (z y : Y) (M : ℕ) (A B : k[X]) :
    z ^ M * (aeval z A + aeval z B * y) = aeval z (X ^ M * A) + aeval z (X ^ M * B) * y := by
  simp only [map_mul, map_pow, aeval_X]; ring

end

end KloostermanPolynomialReduction
end G
end PadicSections
