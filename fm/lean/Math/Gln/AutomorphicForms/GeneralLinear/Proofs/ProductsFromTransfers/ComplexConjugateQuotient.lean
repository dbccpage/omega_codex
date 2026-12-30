import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.UnramifiedHeckeCharacters

open NumberField IsDedekindDomain Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ComplexConjugateQuotient
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ProductsFromTransfers

lemma q1 (z : ℂ) (hz : z ≠ 0) : z / conj z = (z / ‖z‖) ^ 2 := by
  have h1 : conj z ≠ 0 := by simpa using hz
  have h2 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h3 := Complex.mul_conj' z
  rw [div_pow, div_eq_div_iff h1 (pow_ne_zero 2 h2), ← h3]; ring

lemma q2 (z : ℂ) (hz : z ≠ 0) : conj z / z = ((z / ‖z‖) ^ 2)⁻¹ := by
  rw [← q1 z hz, inv_div]

end GeneralLinearForms.Proofs₂.ComplexConjugateQuotient
