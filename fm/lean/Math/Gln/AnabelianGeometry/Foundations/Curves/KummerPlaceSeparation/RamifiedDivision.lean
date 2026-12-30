import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.PolynomialRing
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.DiscreteDenominators

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem exists_mul_add_mul_eq_one_of_prime_not_dvd {l : ℕ} (hl : l.Prime) {m : ℤ} (hlm : ¬ (l : ℤ) ∣ m) :
    ∃ a b : ℤ, a * m + b * l = 1 := by
  have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hc : IsCoprime (l : ℤ) m := (Prime.coprime_iff_not_dvd hp).2 hlm
  obtain ⟨b, a, h⟩ := hc
  exact ⟨a, b, by linarith⟩

theorem ramified_kummer_division_step {P : ValuationSubring F} {Q₁ Q₂ : ValuationSubring F'}
    (h₁ : Q₁.comap (algebraMap F F') = P) (h₂ : Q₂.comap (algebraMap F F') = P)
    {t τ : F} (htmax : ∀ a : F, P.valuation a < 1 → P.valuation a ≤ P.valuation t)
    (hτt : P.valuation τ = P.valuation t) (hτ0 : τ ≠ 0) {l : ℕ} (hl : 0 < l) {π : F'}
    (hπ1 : Q₁.valuation π < 1) (hπ2 : π ∈ Q₂) (hπτ : algebraMap F F' τ = π ^ l) :
    ∀ r ∈ ValuationCoeffPolySubring P π, Q₁.valuation r < 1 →
      ∃ s ∈ ValuationCoeffPolySubring P π, Q₂.valuation s = 1 ∧
        ∃ r' ∈ ValuationCoeffPolySubring P π, s * r = π * r' := by
  rintro r ⟨p, hp, rfl⟩ hr
  have hπQ : π ∈ Q₁ := (Q₁.valuation_le_one_iff _).1 hπ1.le
  have hdx : aeval π (divX p) ∈ Q₁ :=
    valuationCoeffPolySubring_sub P Q₁ h₁ hπQ ⟨divX p, fun i => by rw [coeff_divX]; exact hp _, rfl⟩
  have hsplit : aeval π p = aeval π (divX p) * π + algebraMap F F' (p.coeff 0) := by
    conv_lhs => rw [← divX_mul_X_add p]
    simp
  have hc1 : Q₁.valuation (algebraMap F F' (p.coeff 0)) < 1 := by
    have e : algebraMap F F' (p.coeff 0) = aeval π p - aeval π (divX p) * π := by
      rw [hsplit]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hr ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((Q₁.valuation_le_one_iff _).2 hdx)).trans_lt hπ1
  have hc : P.valuation (p.coeff 0) < 1 := (valuation_algebraMap_lt_one_iff₂ h₁ _).1 hc1
  have hb : p.coeff 0 / τ ∈ P := by
    rw [← P.valuation_le_one_iff, map_div₀, hτt]
    have hv : P.valuation t ≠ 0 := by rw [← hτt]; exact (Valuation.ne_zero_iff _).2 hτ0
    exact div_le_one_of_le₀ (htmax _ hc) zero_le
  refine ⟨1, ⟨1, fun i => ?_, by simp⟩, by simp, aeval π (C (p.coeff 0 / τ) * X ^ (l - 1) + divX p),
    ⟨_, fun i => ?_, rfl⟩, ?_⟩
  · rw [coeff_one]; split_ifs
    · exact P.one_mem
    · exact P.zero_mem
  · rw [coeff_add, coeff_C_mul_X_pow, coeff_divX]
    refine P.add_mem _ _ ?_ (hp _)
    split_ifs
    · exact hb
    · exact P.zero_mem
  · rw [one_mul, hsplit, map_add, map_mul, aeval_C, aeval_X_pow, map_div₀, hπτ]
    have hπ0 : π ≠ 0 := by
      rintro rfl
      rw [zero_pow hl.ne', map_eq_zero_iff _ (algebraMap F F').injective] at hπτ
      exact hτ0 hπτ
    have hpow : π ^ l = π * π ^ (l - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]
    field_simp
    ring

end G
end PadicSections
