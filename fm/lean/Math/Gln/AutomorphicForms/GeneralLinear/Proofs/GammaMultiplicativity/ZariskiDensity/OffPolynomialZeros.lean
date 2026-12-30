import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZariskiDensityOffZeros
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground

theorem main : ZariskiDenseDiffZeroLocus := by
  intro n D p₀ hD h0 p hp
  have : p * p₀ = 0 := hD _ fun x hx => by
    rw [map_mul]
    by_cases h : MvPolynomial.eval x p₀ = 0
    · rw [h, mul_zero]
    · rw [hp x ⟨hx, h⟩, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right h0

end GeneralLinearForms.Proofs₂.ZariskiDensityOffZeros
