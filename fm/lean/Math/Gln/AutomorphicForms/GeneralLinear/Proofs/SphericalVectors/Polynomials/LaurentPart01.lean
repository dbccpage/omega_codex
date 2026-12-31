import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.WhittakerValue

open Polynomial Filter
open scoped Classical Topology

namespace GeneralLinearForms.Proofs₂.SphericalLaurentPolynomials
open GeneralLinearForms.SphericalVectors GeneralLinearForms.GammaMultiplicativity

theorem main : LaurentPolynomialZariskiExt := by
  intro n D f g hD hDT hf hg hfg β hβ
  obtain ⟨p, N, hp⟩ := hf
  obtain ⟨q, M, hq⟩ := hg
  have ev : ∀ x : Fin n → ℂ, MvPolynomial.eval x
      (p * (∏ i, MvPolynomial.X i) ^ M - q * (∏ i, MvPolynomial.X i) ^ N)
      = MvPolynomial.eval x p * (∏ i, x i) ^ M - MvPolynomial.eval x q * (∏ i, x i) ^ N := by
    intro x
    simp only [map_sub, map_mul, map_pow, map_prod, MvPolynomial.eval_X]
  have h0 := hD (p * (∏ i, MvPolynomial.X i) ^ M - q * (∏ i, MvPolynomial.X i) ^ N) (by
    intro x hx
    rw [ev, ← hp x (hDT hx), ← hq x (hDT hx), hfg x hx]
    ring)
  have h1 := ev β
  rw [h0, map_zero, ← hp β hβ, ← hq β hβ] at h1
  have hP : (∏ i, β i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hβ i
  have h2 : (f β - g β) * ((∏ i, β i) ^ N * (∏ i, β i) ^ M) = 0 := by
    linear_combination -h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hP))

end GeneralLinearForms.Proofs₂.SphericalLaurentPolynomials
