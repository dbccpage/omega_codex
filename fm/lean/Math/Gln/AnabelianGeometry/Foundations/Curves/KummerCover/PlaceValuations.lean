import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

namespace PadicSections
namespace G
namespace CoveringPlaceComap

theorem exists_place_of_transcendental {ka L : Type} [Field ka] [Field L] [Algebra ka L] (t : L)
    (ht : Transcendental ka t) : ∃ W : ValuationSubring L, W ≠ ⊤ ∧ ∀ x : ka, algebraMap ka L x ∈ W := by
  let R : Subring L := (integralClosure ka L).toSubring
  have htR : t ∉ R := fun h => ht ((mem_integralClosure_iff ka L).1 (show t ∈ integralClosure ka L from h)).isAlgebraic
  obtain ⟨V, hV, htV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn htR
  refine ⟨V, fun h => htV (h ▸ trivial), fun x => hV ?_⟩
  exact (show algebraMap ka L x ∈ integralClosure ka L from isIntegral_algebraMap)

theorem valuation_eq_one_iff_mem_inv_mem₇ {L : Type} [Field L] (v : ValuationSubring L) {x : L} (hx : x ≠ 0) :
    v.valuation x = 1 ↔ x ∈ v ∧ x⁻¹ ∈ v := by
  rw [← v.valuation_le_one_iff, ← v.valuation_le_one_iff, map_inv₀]
  have h0 : v.valuation x ≠ 0 := by simpa using hx
  constructor
  · intro h; simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem valuationSubring_pow_mem_iff₉ {L : Type} [Field L] (W : ValuationSubring L) (x : L) {n : ℕ}
    (hn : n ≠ 0) : x ^ n ∈ W ↔ x ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hn

theorem valuation_eq_one_of_valuation_pow {L : Type} [Field L] (v : ValuationSubring L) {y : L} {n : ℕ} (hn : n ≠ 0)
    (hy : y ≠ 0) (h : v.valuation (y ^ n) = 1) : v.valuation y = 1 := by
  rw [valuation_eq_one_iff_mem_inv_mem₇ v (pow_ne_zero n hy), ← inv_pow, valuationSubring_pow_mem_iff₉ v _ hn,
    valuationSubring_pow_mem_iff₉ v _ hn] at h
  exact (valuation_eq_one_iff_mem_inv_mem₇ v hy).2 h

theorem valuation_map_eq_one_of_comap₆ {K L : Type} [Field K] [Field L] (f : K →+* L) (v : ValuationSubring L) {x : K}
    (hx : x ≠ 0) (h : (v.comap f).valuation x = 1) : v.valuation (f x) = 1 := by
  rw [valuation_eq_one_iff_mem_inv_mem₇ _ hx] at h
  rw [valuation_eq_one_iff_mem_inv_mem₇ v ((map_ne_zero f).2 hx), ← map_inv₀]
  exact h

theorem valuation_top_apply_eq_one {L : Type} [Field L] {x : L} (hx : x ≠ 0) :
    (⊤ : ValuationSubring L).valuation x = 1 :=
  (valuation_eq_one_iff_mem_inv_mem₇ ⊤ hx).2 ⟨trivial, trivial⟩

end CoveringPlaceComap
end G
end PadicSections
