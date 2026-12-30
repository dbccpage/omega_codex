import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.PlacesAndPrimes.Localization

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open NumberField

theorem pow_absNorm_sub_mem_pu (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ))
    (hu : u ≠ ⊤) (x : 𝓞 (Fx W)) : x ^ Ideal.absNorm (pu W u) - x ∈ pu W u := by
  haveI := pu_isMaximal W u hu
  letI := Ideal.Quotient.field (pu W u)
  letI := Fintype.ofFinite (𝓞 (Fx W) ⧸ pu W u)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

theorem valuation_pow_absNorm_sub_lt_one_of_integer (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ))
    (hu : u ≠ ⊤) (x : 𝓞 (Fx W)) :
    u.valuation ((((x : Fx W) : HE.Cl ℚ)) ^ Ideal.absNorm (pu W u) - ((x : Fx W) : HE.Cl ℚ)) < 1 := by
  have h := (mem_pu_iff_valuation_lt_one W u _).mp (pow_absNorm_sub_mem_pu W u hu x)
  simpa using h

theorem valuation_pow_absNorm_sub_lt_one (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ))
    (hu : u ≠ ⊤) (a : Fx W) (ha : (a : HE.Cl ℚ) ∈ u) :
    u.valuation ((a : HE.Cl ℚ) ^ Ideal.absNorm (pu W u) - (a : HE.Cl ℚ)) < 1 := by
  obtain ⟨b, s, hs, h⟩ := (mem_iff_exists_denominator_notMem_pu W u hu a).mp ha
  set q := Ideal.absNorm (pu W u)
  set A : HE.Cl ℚ := (a : HE.Cl ℚ)
  set S : HE.Cl ℚ := ((s : Fx W) : HE.Cl ℚ)
  set Bb : HE.Cl ℚ := ((b : Fx W) : HE.Cl ℚ)
  have hAS : A * S = Bb := by
    have := congrArg (fun y : Fx W => (y : HE.Cl ℚ)) h
    simpa [A, S, Bb] using this
  have vS : u.valuation S = 1 := valuation_eq_one_of_notMem_pu W u s hs
  have hb : u.valuation (Bb ^ q - Bb) < 1 := valuation_pow_absNorm_sub_lt_one_of_integer W u hu b
  have hs' : u.valuation (S ^ q - S) < 1 := valuation_pow_absNorm_sub_lt_one_of_integer W u hu s
  have vA : u.valuation A ≤ 1 := (u.valuation_le_one_iff A).mpr ha
  have hid : (A ^ q - A) * S ^ q = (Bb ^ q - Bb) - A * (S ^ q - S) := by
    rw [← hAS]; ring
  have hR : u.valuation ((Bb ^ q - Bb) - A * (S ^ q - S)) < 1 := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb ?_)
    rw [Valuation.map_mul]
    calc u.valuation A * u.valuation (S ^ q - S) ≤ 1 * u.valuation (S ^ q - S) :=
          mul_le_mul_of_nonneg_right vA zero_le
      _ < 1 := by rw [one_mul]; exact hs'
  rw [← hid, Valuation.map_mul, Valuation.map_pow, vS, one_pow, mul_one] at hR
  exact hR

end RealQuadraticModularity
end G
end PadicSections
