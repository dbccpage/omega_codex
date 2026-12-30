import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
noncomputable section
open Classical IntermediateField
namespace PadicSections.G
open PadicSections.B

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem pow_ne_of_isUnif (w : HPlace κ F) {t : F} (ht : IsUnif w t) {l : ℕ} (hl : 2 ≤ l) :
    ∀ b : F, b ^ l ≠ t := by
  intro b hb
  have h0 := Voc_unif_ne_zero w ht
  set v := w.1.valuation
  have hvt : v t = v b ^ l := by rw [← hb, map_pow]
  have hb0 : v b ≠ 0 := by
    intro h; apply h0; rw [hvt, h, zero_pow (by omega)]
  have hb1 : v b < 1 := by
    by_contra h; push_neg at h
    have : 1 ≤ v b ^ l := one_le_pow₀ h
    exact absurd ht.1 (not_lt.mpr (hvt ▸ this))
  have hle : v b ≤ v t := ht.2 b hb1
  have hpos : 0 < v b := zero_lt_iff.mpr hb0
  have hlt : v b ^ (l - 1) < 1 := pow_lt_one₀ zero_le' hb1 (by omega)
  have : v b ^ l < v b := by
    have e : v b ^ l = v b ^ (l - 1) * v b := by rw [← pow_succ]; congr 1; omega
    rw [e]; exact mul_lt_of_lt_one_left hpos hlt
  exact absurd (hle.trans_eq hvt) (not_le.mpr this)

theorem transcendental_of_isUnif₂ (hF : IsFunField κ F) (w : HPlace κ F) {t : F} (ht : IsUnif w t) :
    Transcendental κ t := by
  intro halg
  obtain ⟨c, hc⟩ := hF.2.2 t halg
  have h0 := Voc_unif_ne_zero w ht
  set v := w.1.valuation
  have htne : t ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have hinv : v t⁻¹ ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ← hc, ← map_inv₀]
    exact w.2.1 _
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr h0)] at hinv
  exact absurd ht.1 (not_lt.mpr hinv)

end PadicSections.G
