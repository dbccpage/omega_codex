import Gln.AbelianVarieties.ThetaFunctions.Ramification.Part01
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace ThetaGeometricPoints.ValuationOfEmbedding

open NumberField Five IsDedekindDomain WithZero
variable {K : Fld} [NumberField K] {w : FinitePrime₄ K}

theorem prime_eq (E : Emb w) : ArithmeticLemmas.prime (E.e.comp (algebraMap K Qb)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem val_le (E : Emb w) {a : K} : w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := ArithmeticLemmas.val_le_one_iff (E.e.comp (algebraMap K Qb)) (z := a)
  rwa [prime_eq] at this

theorem val_lt (E : Emb w) {a : K} : w.valuation K a < 1 ↔ ‖E.e a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := val_le E (a := a⁻¹)
  have h1 : 0 < w.valuation K a := zero_lt_iff.2 ((map_ne_zero _).2 ha)
  have h2 : 0 < ‖E.e a‖ := by simpa using ha
  rw [map_inv₀, inv_le_one₀ h1, IntermediateField.coe_inv, map_inv₀, norm_inv, inv_le_one₀ h2] at h
  rw [← not_le, ← not_le, h]

end ThetaGeometricPoints.ValuationOfEmbedding
