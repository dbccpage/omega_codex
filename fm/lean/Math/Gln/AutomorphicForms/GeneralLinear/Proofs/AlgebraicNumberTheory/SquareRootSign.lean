import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.FrobeniusSquareRoot
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.NumberFieldPlaces

theorem card_odd {k : Type} [Field k] [NumberField k] (v : Pl k) (h2 : (2 : 𝓞 k) ∉ v.asIdeal) :
    Nat.card (𝓞 k ⧸ v.asIdeal) % 2 = 1 := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 k ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  rw [Nat.card_eq_fintype_card]
  apply FiniteField.odd_card_of_char_ne_two
  intro h
  apply h2
  have h0 := ringChar.Nat.cast_ringChar (R := 𝓞 k ⧸ v.asIdeal)
  rw [h] at h0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact_mod_cast h0

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L]

theorem two_delta_not_mem (d : 𝓞 k) (δ : 𝓞 L) (hδ : δ ^ 2 = algebraMap (𝓞 k) (𝓞 L) d) (W : Pl L)
    (h2 : 2 * d ∉ (W.under (𝓞 k)).asIdeal) : 2 * δ ∉ W.asIdeal := by
  intro h
  apply h2
  have h4 : algebraMap (𝓞 k) (𝓞 L) (2 * (2 * d)) ∈ W.asIdeal := by
    have := W.asIdeal.mul_mem_left (2 * δ) h
    convert this using 1
    rw [map_mul, map_mul, map_ofNat]
    linear_combination (-4 : 𝓞 L) * hδ
  have h4' : 2 * (2 * d) ∈ (W.under (𝓞 k)).asIdeal := Ideal.mem_comap.mpr h4
  rcases (W.under (𝓞 k)).isPrime.mem_or_mem h4' with h | h
  · exact Ideal.mul_mem_right _ _ h
  · exact h

theorem sign (d : 𝓞 k) (δ : 𝓞 L) (hδ : δ ^ 2 = algebraMap (𝓞 k) (𝓞 L) d) (s : Gal(L/k)) :
    s • δ = δ ∨ s • δ = -δ := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← smul_pow', hδ, smul_algebraMap]

end GeneralLinearForms.Proofs₂.FrobeniusSquareRoot
