import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

open Classical

namespace PadicSections.G
namespace ExpansionRemainder

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem rem (V : B.HPlace Ω F) {τ : F} (hτ : B.IsUnif V τ) (dr : Derivation Ω F F) (hne : dr τ ≠ 0)
    (hreg : ∀ u ∈ V.1, dr u / dr τ ∈ V.1) (n : ℕ) (r : F)
    (hr : V.1.valuation r ≤ V.1.valuation τ ^ (n + 1)) :
    V.1.valuation (dr r / dr τ) ≤ V.1.valuation τ ^ n := by
  have h0 : τ ≠ 0 := fun h => B.Voc_unif_ne_zero V hτ (by rw [h, map_zero])
  have hv0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  set u := r / τ ^ (n + 1) with hu
  have hru : r = τ ^ (n + 1) * u := by rw [hu]; field_simp
  have humem : u ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, hu, map_div₀, map_pow]
    exact div_le_one_of_le₀ hr zero_le'
  have hdr : dr r / dr τ = ((n + 1 : ℕ) : F) * τ ^ n * u + τ ^ (n + 1) * (dr u / dr τ) := by
    rw [hru, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    field_simp
    ring
  rw [hdr]
  have hvτ : V.1.valuation τ ≤ 1 := hτ.1.le
  apply V.1.valuation.map_add_le
  · rw [map_mul, map_mul, map_pow]
    have h1 : V.1.valuation ((n + 1 : ℕ) : F) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (natCast_mem V.1 _)
    have h2 : V.1.valuation u ≤ 1 := (V.1.valuation_le_one_iff _).2 humem
    calc V.1.valuation ((n + 1 : ℕ) : F) * V.1.valuation τ ^ n * V.1.valuation u
        ≤ 1 * V.1.valuation τ ^ n * 1 := by gcongr
      _ = V.1.valuation τ ^ n := by rw [one_mul, mul_one]
  · rw [map_mul, map_pow, pow_succ]
    have h3 : V.1.valuation (dr u / dr τ) ≤ 1 := (V.1.valuation_le_one_iff _).2 (hreg u humem)
    calc V.1.valuation τ ^ n * V.1.valuation τ * V.1.valuation (dr u / dr τ)
        ≤ V.1.valuation τ ^ n * 1 * 1 := by gcongr
      _ = V.1.valuation τ ^ n := by rw [mul_one, mul_one]

end ExpansionRemainder
end PadicSections.G
