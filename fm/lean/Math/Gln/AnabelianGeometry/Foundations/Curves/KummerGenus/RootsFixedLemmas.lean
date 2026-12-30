import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.ValuationAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.RootsExist
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.IntegralComap
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.RootIntegral
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLift

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_eq_one_iff_mem_and_inv_mem₂ {T : Type} [Field T] (W : ValuationSubring T) {b : T} (hb : b ≠ 0) :
    W.valuation b = 1 ↔ b ∈ W ∧ b⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < W.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  rw [inv_le_one₀ h0]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem comap_valuation_eq_one_iff_of_ne_zero {E T : Type} [Field E] [Field T] (i : E →+* T)
    (W : ValuationSubring T) {b : E} (hb : b ≠ 0) :
    (W.comap i).valuation b = 1 ↔ W.valuation (i b) = 1 := by
  rw [valuation_eq_one_iff_mem_and_inv_mem₂ _ hb, valuation_eq_one_iff_mem_and_inv_mem₂ _ ((map_ne_zero i).2 hb)]
  simp only [ValuationSubring.mem_comap, map_inv₀]

theorem valuation_comap_lt_one_iff₁₀ {E T : Type} [Field E] [Field T] (i : E →+* T)
    (W : ValuationSubring T) (b : E) :
    (W.comap i).valuation b < 1 ↔ W.valuation (i b) < 1 := by
  rw [valuation_lt_one_iff_mem_and_eq_zero_or_inv_notMem, valuation_lt_one_iff_mem_and_eq_zero_or_inv_notMem]
  simp only [ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuation_eq_one_of_pow_eq_one₇ {T : Type} [Field T] (W : ValuationSubring T) (u : T) {l : ℕ}
    (hl : 0 < l) (h : W.valuation (u ^ l) = 1) : W.valuation u = 1 := by
  rw [map_pow] at h
  rcases lt_trichotomy (W.valuation u) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 hl.ne'))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hl.ne'))

end G
end PadicSections
