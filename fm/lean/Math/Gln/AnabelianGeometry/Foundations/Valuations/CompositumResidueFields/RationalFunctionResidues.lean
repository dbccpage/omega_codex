import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.CoprimeUnit

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem valuation_pow_sub_lt_one_of_mem_adjoin {M k : Type} [Field M] [Field k] [Algebra k M] (p s : ℕ)
    [Fact p.Prime] [CharP M p]
    (v : ValuationSubring M) (hk : ∀ c : k, algebraMap k M c ∈ v) (hkN : ∀ c : k, c ^ (p ^ s) = c)
    (t : M) (ht : t ∈ v) (π : Polynomial k) (hπ : Irreducible π)
    (hπt : v.valuation (aeval t π) < 1) (htN : v.valuation (t ^ (p ^ s) - t) < 1)
    (z : M) (hz : z ∈ IntermediateField.adjoin k {t}) (hzv : z ∈ v) :
    v.valuation (z ^ (p ^ s) - z) < 1 := by
  have hN1 : p ^ s ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsmall : ∀ w : M, v.valuation w < 1 → v.valuation (w ^ (p ^ s) - w) < 1 := by
    intro w hw
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ hw)
    rw [map_pow]; exact pow_lt_one₀ zero_le hw hN1
  obtain ⟨r, s', rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 hz
  by_cases hs0 : aeval t s' = 0
  · apply hsmall; rw [hs0, div_zero, map_zero]; exact zero_lt_one
  by_cases hr0 : r = 0
  · apply hsmall; rw [hr0, map_zero, zero_div, map_zero]; exact zero_lt_one
  have hs'0 : s' ≠ 0 := by rintro rfl; simp at hs0
  obtain ⟨a, r1, hr1, hr⟩ := WfDvdMonoid.max_power_factor hr0 hπ
  obtain ⟨b, s1, hs1, hs⟩ := WfDvdMonoid.max_power_factor hs'0 hπ
  have ur := valuation_aeval_eq_one_of_not_dvd v hk t ht π r1 hπ hr1 hπt
  have us := valuation_aeval_eq_one_of_not_dvd v hk t ht π s1 hπ hs1 hπt
  have haevalNeZero : aeval t s1 ≠ 0 := by intro h; rw [h, map_zero] at us; exact zero_ne_one us
  have er : aeval t r = aeval t π ^ a * aeval t r1 := by rw [hr, map_mul, map_pow]
  have es : aeval t s' = aeval t π ^ b * aeval t s1 := by rw [hs, map_mul, map_pow]
  rw [er, es] at hzv ⊢
  rw [es] at hs0
  have hPb : aeval t π ^ b ≠ 0 := fun h => hs0 (by rw [h, zero_mul])
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    have hP0 : aeval t π ≠ 0 := fun h => hPb (by rw [h, zero_pow (by omega)])
    have hzv' := (v.valuation_le_one_iff _).2 hzv
    have ez : aeval t π ^ a * aeval t r1 / (aeval t π ^ b * aeval t s1) *
        (aeval t π ^ (b - a) * aeval t s1) = aeval t r1 := by
      have hb : aeval t π ^ b = aeval t π ^ a * aeval t π ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_cancel' hab.le]
      rw [hb]
      field_simp
    have := congrArg v.valuation ez
    rw [map_mul, map_mul, map_pow, us, ur, mul_one] at this
    have hlt : v.valuation (aeval t π) ^ (b - a) < 1 := pow_lt_one₀ zero_le hπt (by omega)
    have h2 := lt_of_le_of_lt (mul_le_of_le_one_left' hzv') hlt
    rw [this] at h2
    exact lt_irrefl _ h2
  · subst hab
    have ez : aeval t π ^ a * aeval t r1 / (aeval t π ^ a * aeval t s1) =
        aeval t r1 / aeval t s1 := mul_div_mul_left _ _ hPb
    rw [ez]
    have fr := aeval_pow_frobenius_of_constants_fixed p s hkN t r1
    have fs := aeval_pow_frobenius_of_constants_fixed p s hkN t s1
    have e3 : ∀ A B : M, B ≠ 0 → (A / B) ^ (p ^ s) - A / B =
        (A ^ (p ^ s) * B - A * B ^ (p ^ s)) / B ^ (p ^ s + 1) := by
      intro A B hB
      rw [div_pow, eq_div_iff (pow_ne_zero _ hB), sub_mul, pow_succ]
      field_simp
    have e2 : (aeval t r1 / aeval t s1) ^ (p ^ s) - aeval t r1 / aeval t s1 =
        ((aeval (t ^ (p ^ s)) r1 - aeval t r1) * aeval t s1 -
          aeval t r1 * (aeval (t ^ (p ^ s)) s1 - aeval t s1)) / aeval t s1 ^ (p ^ s + 1) := by
      rw [e3 _ _ haevalNeZero, fr, fs]; ring
    rw [e2, map_div₀, map_pow, us, one_pow, div_one]
    have d1 := valuation_aeval_sub_aeval_le v hk (t ^ (p ^ s)) t (pow_mem ht _) ht r1
    have d2 := valuation_aeval_sub_aeval_le v hk (t ^ (p ^ s)) t (pow_mem ht _) ht s1
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, us, mul_one]; exact lt_of_le_of_lt d1 htN
    · rw [map_mul, ur, one_mul]; exact lt_of_le_of_lt d2 htN
  · apply hsmall
    by_cases hP0 : aeval t π = 0
    · rw [hP0, zero_pow (by omega), zero_mul, zero_div, map_zero]; exact zero_lt_one
    have ez : aeval t π ^ a * aeval t r1 / (aeval t π ^ b * aeval t s1) =
        aeval t π ^ (a - b) * (aeval t r1 / aeval t s1) := by
      have ha : aeval t π ^ a = aeval t π ^ b * aeval t π ^ (a - b) := by
        rw [← pow_add, Nat.add_sub_cancel' hab.le]
      rw [ha]
      field_simp
    rw [ez, map_mul, map_div₀, ur, us, div_one, mul_one, map_pow]
    exact pow_lt_one₀ zero_le hπt (by omega)

end KummerReductionSourceData
end G
end PadicSections
