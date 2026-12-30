import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.WeightAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.PolynomialLemmas
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Fractions

noncomputable section

namespace PadicSections
namespace G
namespace KloostermanPolePlaceUnique

open Polynomial KloostermanPoleValuation KloostermanPolynomialReduction

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem crit (N : ℕ) (hN : Odd N) (c : k) (z y : Y)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N) (V : B.HPlace k Y) (hzV : z ∉ V.1)
    (A1 B1 A2 B2 : k[X]) (h2 : ¬ (A2 = 0 ∧ B2 = 0)) :
    (aeval z A1 + aeval z B1 * y) / (aeval z A2 + aeval z B2 * y) ∈ V.1 ↔
      (A1 = 0 ∧ B1 = 0) ∨ DD N A1 B1 ≤ DD N A2 B2 := by
  obtain ⟨hz, -, -⟩ := valuation_at_infinity_of_artinSchreier N (by obtain ⟨r, hr⟩ := hN; omega) c z y hrel V hzV
  have hP2 : aeval z A2 + aeval z B2 * y ≠ 0 := fun h => h2 (indep N hN c z y hrel V hzV A2 B2 h)
  by_cases h1 : A1 = 0 ∧ B1 = 0
  · simp [h1.1, h1.2]
  · rw [← V.1.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hP2)),
      ← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero, vAB N hN c z y hrel V hzV A1 B1 h1,
      vAB N hN c z y hrel V hzV A2 B2 h2, pow_le_pow_iff_right₀ hz]
    exact (or_iff_right h1).symm

theorem uniq (N : ℕ) (hN : Odd N) (c : k) (z y : Y) (hz : Transcendental k z)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y))
    (V W : B.HPlace k Y) (hV : z ∉ V.1) (hW : z ∉ W.1) : V = W := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ isAlgebraic_zero)
  apply Subtype.ext
  ext x
  obtain ⟨α, β, hβ, rfl⟩ := exists_eq_bivariateAeval_div z y hgen x
  obtain ⟨M1, A1, B1, h1⟩ := lev N c z y hz0 hrel α
  obtain ⟨M2, A2, B2, h2⟩ := lev N c z y hz0 hrel β
  have e : BivariateAeval z y α / BivariateAeval z y β =
      (aeval z (X ^ M2 * A1) + aeval z (X ^ M2 * B1) * y) /
        (aeval z (X ^ M1 * A2) + aeval z (X ^ M1 * B2) * y) := by
    rw [← pad, ← pad, ← h1, ← h2,
      show z ^ M2 * (z ^ M1 * BivariateAeval z y α) = z ^ (M1 + M2) * BivariateAeval z y α by ring,
      show z ^ M1 * (z ^ M2 * BivariateAeval z y β) = z ^ (M1 + M2) * BivariateAeval z y β by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hz0)]
  have h2' : ¬ (X ^ M1 * A2 = 0 ∧ X ^ M1 * B2 = 0) := by
    intro h
    apply hβ
    have h3 : z ^ M1 * (z ^ M2 * BivariateAeval z y β) = 0 := by
      rw [h2, pad, h.1, h.2]; simp
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hz0))).resolve_left
      (pow_ne_zero _ hz0)
  rw [e]
  change _ ∈ V.1 ↔ _ ∈ W.1
  rw [crit N hN c z y hrel V hV _ _ _ _ h2', crit N hN c z y hrel W hW _ _ _ _ h2']

end

end KloostermanPolePlaceUnique
end G
end PadicSections
