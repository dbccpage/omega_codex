import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.ComplementaryFactor

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra F F'] [Algebra K F']
  [IsScalarTower K F F']

theorem valuation_eq_one_of_pow_eq_unit {P : ValuationSubring F} {Q : ValuationSubring F'}
    (hQ : Q.comap (algebraMap F F') = P) {l : ℕ} (hl : 0 < l) {u : F} (hu1 : P.valuation u = 1)
    {z : F'} (hz : z ^ l = algebraMap F F' u) : Q.valuation z = 1 := by
  have h1 : Q.valuation z ^ l = 1 := by rw [← map_pow, hz, valuation_algebraMap_eq_one_of_comap_eq hQ hu1]
  rcases lt_trichotomy (Q.valuation z) 1 with h | h | h
  · exact absurd h1 (ne_of_lt (pow_lt_one₀ zero_le h hl.ne'))
  · exact h
  · exact absurd h1 (ne_of_gt (one_lt_pow₀ h hl.ne'))

theorem valuationSubring_le_of_root_sub_const_lt_one (P : HPlace K F) {t : F} (ht0 : t ≠ 0) (htu : P.1.valuation t < 1)
    (htmax : ∀ a : F, P.1.valuation a < 1 → P.1.valuation a ≤ P.1.valuation t)
    (hdisc : ∀ a : F, a ≠ 0 → ∃ n : ℤ, P.1.valuation a = P.1.valuation t ^ n)
    {l : ℕ} (hl : 0 < l) {ζ w : K} (hζ : IsPrimitiveRoot ζ l) (hw : w ≠ 0) {u : F}
    (hu1 : P.1.valuation u = 1) (hu : P.1.valuation (u - algebraMap K F (w ^ l)) < 1) {z : F'}
    (hz : z ^ l = algebraMap F F' u) (hzgen : IntermediateField.adjoin F ({z} : Set F') = ⊤)
    (Q₁ Q₂ : ValuationSubring F') (h₁ : Q₁.comap (algebraMap F F') = P.1)
    (h₂ : Q₂.comap (algebraMap F F') = P.1) (hz1 : Q₁.valuation (z - algebraMap K F' w) < 1)
    (hz2 : Q₂.valuation (z - algebraMap K F' w) < 1) : Q₁ ≤ Q₂ := by
  have hzQ1 : z ∈ Q₁ := (Q₁.valuation_le_one_iff _).1 (valuation_eq_one_of_pow_eq_unit h₁ hl hu1 hz).le
  have hzQ2 : z ∈ Q₂ := (Q₂.valuation_le_one_iff _).1 (valuation_eq_one_of_pow_eq_unit h₂ hl hu1 hz).le
  have hzint : IsIntegral F z := ⟨X ^ l - C u, monic_X_pow_sub_C u hl.ne', by simp [hz]⟩
  have hg := exists_eq_aeval_of_adjoin_eq_top hzint hzgen
  have hN := exists_mul_pow_mem_of_uniformizer htu ht0 hdisc (rfl : P.1.valuation t = P.1.valuation t)
  have ht'0 : algebraMap F F' t ≠ 0 := (map_ne_zero_iff _ (algebraMap F F').injective).2 ht0
  have htP : t ∈ P.1 := (P.1.valuation_le_one_iff _).1 htu.le
  have hrep := exists_eq_valuationCoeffPoly_div_pow P.1 z (algebraMap F F' t) t 1 htP (by rw [pow_one]) ht'0 hg hN
  have hdesc := div_pow_mem_of_div_pow_mem Q₁ Q₂ (ValuationCoeffPolySubring P.1 z) (algebraMap F F' t) ht'0
    ((valuation_algebraMap_lt_one_iff₂ h₁ t).2 htu) (valuationCoeffPolySubring_sub P.1 Q₁ h₁ hzQ1)
    (valuationCoeffPolySubring_sub P.1 Q₂ h₂ hzQ2)
    (unramified_kummer_division_step P h₁ h₂ ht0 htmax hl hζ hw hu hz hz1 hz2 hzQ1)
  intro x hx
  obtain ⟨n, r, hr, rfl⟩ := hrep x
  exact hdesc n r hr hx

end G
end PadicSections
