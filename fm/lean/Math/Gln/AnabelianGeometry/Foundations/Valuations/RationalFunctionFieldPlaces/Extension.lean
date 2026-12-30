import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Constants

noncomputable section

namespace PadicSections
namespace G
namespace ValuationSubringExtension

open HE

variable (p : ℕ) [Fact p.Prime]

theorem nonunit_iff {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (x : V) :
    ¬ IsUnit x ↔ V.valuation (x : Ω) < 1 := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, V.valuation_lt_one_iff]

theorem extend (L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) (w : ValuationSubring L) :
    ∃ W : ValuationSubring (RatFuncZModClosure p), (∀ z : L, z ∈ w ↔ (z : RatFuncZModClosure p) ∈ W) ∧
      ∀ z : L, z ∈ w → (w.valuation z < 1 ↔ W.valuation (z : RatFuncZModClosure p) < 1) := by
  set f : w →+* RatFuncZModClosure p := L.val.toRingHom.comp w.subtype
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hsmall : ∀ z : L, ∀ hz : z ∈ w, (w.valuation z < 1 ↔ W.valuation (z : RatFuncZModClosure p) < 1) := by
    intro z hz
    have e1 := nonunit_iff w ⟨z, hz⟩
    have e2 := nonunit_iff W (f.codRestrict W.toSubring hW ⟨z, hz⟩)
    rw [← e1]
    have e3 : ((f.codRestrict W.toSubring hW ⟨z, hz⟩ : W) : RatFuncZModClosure p) = (z : RatFuncZModClosure p) := rfl
    rw [e3] at e2
    rw [← e2, not_iff_not]
    constructor
    · intro h; exact h.map _
    · intro h; exact hloc.map_nonunit _ h
  refine ⟨W, fun z => ⟨fun hz => hW ⟨z, hz⟩, fun hzW => ?_⟩, hsmall⟩
  by_contra hz
  have hzi : z⁻¹ ∈ w := (w.mem_or_inv_mem z).resolve_left hz
  have hz0 : z ≠ 0 := by rintro rfl; exact hz w.zero_mem
  have hlt : w.valuation z⁻¹ < 1 := by
    rw [map_inv₀]
    have : 1 < w.valuation z := by
      rw [← not_le, w.valuation_le_one_iff]; exact hz
    exact inv_lt_one_of_one_lt₀ this
  have h2 := (hsmall z⁻¹ hzi).mp hlt
  have h3 := (W.valuation_le_one_iff _).mpr hzW
  have : ((z⁻¹ : L) : RatFuncZModClosure p) = (z : RatFuncZModClosure p)⁻¹ := by simp
  rw [this, map_inv₀] at h2
  have h4 : W.valuation (z : RatFuncZModClosure p) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact_mod_cast hz0
  exact absurd h3 (not_le.mpr (by
    have h5 := (inv_lt_one_iff₀).mp h2
    rcases h5 with h5 | h5
    · exact absurd h5 (not_le.mpr (zero_lt_iff.mpr h4))
    · exact h5))

end ValuationSubringExtension
end G
end PadicSections
