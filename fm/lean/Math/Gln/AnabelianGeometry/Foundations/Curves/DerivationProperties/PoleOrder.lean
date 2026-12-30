import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

open Classical

namespace PadicSections.G
namespace DerivationBoundAtInfinity

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem unit_of (V : B.HPlace Ω F) {τ u : F} (hτ : B.IsUnif V τ) (h1 : V.1.valuation u ≤ 1)
    (h2 : V.1.valuation τ < V.1.valuation u) : V.1.valuation u = 1 := by
  by_contra h
  exact absurd (hτ.2 u (lt_of_le_of_ne h1 h)) (not_le.2 h2)

theorem mem_of (V : B.HPlace Ω F) {u : F} (h : V.1.valuation u ≤ 1) : u ∈ V.1 :=
  (V.1.valuation_le_one_iff u).1 h

theorem fin_der (V : B.HPlace Ω F) {τ x : F} (hτ : B.IsUnif V τ) (dr : Derivation Ω F F)
    (hne : dr τ ≠ 0) (hreg : ∀ u ∈ V.1, dr u / dr τ ∈ V.1)
    (h1 : V.1.valuation τ ^ 2 < V.1.valuation x) (h2 : V.1.valuation x ≤ V.1.valuation τ) :
    V.1.valuation (dr x / dr τ) = 1 := by
  have hv0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  have h0 : τ ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  have hvpos : 0 < V.1.valuation τ := zero_lt_iff.2 hv0
  set u := x / τ with hu
  have hxu : x = τ * u := by rw [hu]; field_simp
  have hvu : V.1.valuation u = V.1.valuation x / V.1.valuation τ := by rw [hu, map_div₀]
  have hu1 : V.1.valuation u ≤ 1 := by rw [hvu]; exact div_le_one_of_le₀ h2 zero_le'
  have hu2 : V.1.valuation τ < V.1.valuation u := by
    rw [hvu, lt_div_iff₀ hvpos, ← pow_two]; exact h1
  have hu3 := unit_of V hτ hu1 hu2
  have hd : dr x / dr τ = u + τ * (dr u / dr τ) := by
    rw [hxu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hd, add_comm, Valuation.map_add_eq_of_lt_right]
  · exact hu3
  · rw [hu3, map_mul]
    calc V.1.valuation τ * V.1.valuation (dr u / dr τ) ≤ V.1.valuation τ * 1 := by
          gcongr; exact (V.1.valuation_le_one_iff _).2 (hreg u (mem_of V hu1))
      _ < 1 := by rw [mul_one]; exact hτ.1

theorem inf_bound (V : B.HPlace Ω F) {τ x : F} (hτ : B.IsUnif V τ) (dr : Derivation Ω F F)
    (hne : dr τ ≠ 0) (hreg : ∀ u ∈ V.1, dr u / dr τ ∈ V.1) (N : ℕ)
    (h2 : V.1.valuation x ≤ V.1.valuation τ ^ (-(N : ℤ))) :
    V.1.valuation (dr x / dr τ) ≤ V.1.valuation τ ^ (-(N : ℤ) - 1) := by
  have hv0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  have h0 : τ ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  have hvpos : 0 < V.1.valuation τ := zero_lt_iff.2 hv0
  set u := x * τ ^ N with hu
  have hxu : x = u * τ ^ (-(N : ℤ)) := by
    rw [hu, zpow_neg, zpow_natCast]; field_simp
  have hu1 : V.1.valuation u ≤ 1 := by
    rw [hu, map_mul, map_pow]
    calc V.1.valuation x * V.1.valuation τ ^ N ≤ V.1.valuation τ ^ (-(N : ℤ)) * V.1.valuation τ ^ N := by
          gcongr
      _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hv0)]
  have hd : dr x / dr τ = (dr u / dr τ) * τ ^ (-(N : ℤ)) + u * ((-(N : ℤ) : ℤ) : F) * τ ^ (-(N : ℤ) - 1) := by
    rw [hxu, Derivation.leibniz, Derivation.leibniz_zpow, smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
    field_simp
    ring
  have hle : V.1.valuation τ ^ (-(N : ℤ)) ≤ V.1.valuation τ ^ (-(N : ℤ) - 1) :=
    (zpow_le_zpow_iff_right_of_lt_one₀ hvpos hτ.1).2 (by omega)
  rw [hd]
  apply V.1.valuation.map_add_le
  · rw [map_mul, map_zpow₀]
    calc V.1.valuation (dr u / dr τ) * V.1.valuation τ ^ (-(N : ℤ)) ≤ 1 * V.1.valuation τ ^ (-(N : ℤ)) := by
          gcongr; exact (V.1.valuation_le_one_iff _).2 (hreg u (mem_of V hu1))
      _ = V.1.valuation τ ^ (-(N : ℤ)) := one_mul _
      _ ≤ _ := hle
  · rw [map_mul, map_mul, map_zpow₀]
    have hc : V.1.valuation (((-(N : ℤ) : ℤ)) : F) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (intCast_mem V.1 _)
    calc V.1.valuation u * V.1.valuation (((-(N : ℤ) : ℤ)) : F) * V.1.valuation τ ^ (-(N : ℤ) - 1)
        ≤ 1 * 1 * V.1.valuation τ ^ (-(N : ℤ) - 1) := by gcongr
      _ = _ := by rw [one_mul, one_mul]

theorem inf_der (V : B.HPlace Ω F) {τ x : F} (hτ : B.IsUnif V τ) (dr : Derivation Ω F F)
    (hne : dr τ ≠ 0) (hreg : ∀ u ∈ V.1, dr u / dr τ ∈ V.1) (N : ℕ)
    (hN : V.1.valuation ((N : ℕ) : F) = 1)
    (h1 : V.1.valuation τ ^ (-(N : ℤ) + 1) < V.1.valuation x)
    (h2 : V.1.valuation x ≤ V.1.valuation τ ^ (-(N : ℤ))) :
    V.1.valuation (dr x / dr τ) = V.1.valuation τ ^ (-(N : ℤ) - 1) := by
  have hv0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  have h0 : τ ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  have hvpos : 0 < V.1.valuation τ := zero_lt_iff.2 hv0
  set u := x * τ ^ N with hu
  have hxu : x = u * τ ^ (-(N : ℤ)) := by
    rw [hu, zpow_neg, zpow_natCast]; field_simp
  have hvu : V.1.valuation u = V.1.valuation x * V.1.valuation τ ^ (N : ℤ) := by
    rw [hu, map_mul, map_pow, zpow_natCast]
  have hu1 : V.1.valuation u ≤ 1 := by
    rw [hvu]
    calc V.1.valuation x * V.1.valuation τ ^ (N : ℤ) ≤ V.1.valuation τ ^ (-(N : ℤ)) * V.1.valuation τ ^ (N : ℤ) := by
          gcongr
      _ = 1 := by rw [← zpow_add₀ hv0, neg_add_cancel, zpow_zero]
  have hu2 : V.1.valuation τ < V.1.valuation u := by
    rw [hvu]
    have hpos : 0 < V.1.valuation τ ^ (N : ℤ) := zpow_pos hvpos _
    calc V.1.valuation τ = V.1.valuation τ ^ (-(N : ℤ) + 1) * V.1.valuation τ ^ (N : ℤ) := by
          rw [← zpow_add₀ hv0]; simp
      _ < V.1.valuation x * V.1.valuation τ ^ (N : ℤ) := mul_lt_mul_of_pos_right h1 hpos
  have hu3 := unit_of V hτ hu1 hu2
  have hd : dr x / dr τ = (dr u / dr τ) * τ ^ (-(N : ℤ)) + u * ((-(N : ℤ) : ℤ) : F) * τ ^ (-(N : ℤ) - 1) := by
    rw [hxu, Derivation.leibniz, Derivation.leibniz_zpow, smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
    field_simp
    ring
  have hlt : V.1.valuation τ ^ (-(N : ℤ)) < V.1.valuation τ ^ (-(N : ℤ) - 1) :=
    (zpow_lt_zpow_iff_right_of_lt_one₀ hvpos hτ.1).2 (by omega)
  have hsec : V.1.valuation (u * ((-(N : ℤ) : ℤ) : F) * τ ^ (-(N : ℤ) - 1)) =
      V.1.valuation τ ^ (-(N : ℤ) - 1) := by
    rw [map_mul, map_mul, map_zpow₀, hu3, Int.cast_neg, Int.cast_natCast, Valuation.map_neg, hN,
      one_mul, one_mul]
  rw [hd, Valuation.map_add_eq_of_lt_right, hsec]
  rw [hsec, map_mul, map_zpow₀]
  calc V.1.valuation (dr u / dr τ) * V.1.valuation τ ^ (-(N : ℤ)) ≤ 1 * V.1.valuation τ ^ (-(N : ℤ)) := by
        gcongr; exact (V.1.valuation_le_one_iff _).2 (hreg u (mem_of V hu1))
    _ = V.1.valuation τ ^ (-(N : ℤ)) := one_mul _
    _ < _ := hlt

end DerivationBoundAtInfinity
end PadicSections.G
