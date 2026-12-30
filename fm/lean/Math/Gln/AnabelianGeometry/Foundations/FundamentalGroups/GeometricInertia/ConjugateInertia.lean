import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves

namespace PadicSections
namespace G

theorem glGeoA1_lt_iff {L : Type} [Field L] (W : ValuationSubring L) (x : L) :
    W.valuation x < 1 ↔ x ∈ W ∧ (x ≠ 0 → x⁻¹ ∉ W) := by
  by_cases hx : x = 0
  · subst hx; simp
  constructor
  · intro h
    refine ⟨(W.valuation_le_one_iff x).1 h.le, fun _ hi => ?_⟩
    have h2 := (W.valuation_le_one_iff _).2 hi
    rw [map_inv₀] at h2
    have h0 : W.valuation x ≠ 0 := by simpa using hx
    have := inv_le_one₀ (zero_lt_iff.2 h0) |>.1 h2
    exact absurd h (not_lt.2 this)
  · rintro ⟨hm, hn⟩
    have hle := (W.valuation_le_one_iff x).2 hm
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hn hx
      rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

end G
end PadicSections

namespace PadicSections
namespace G

theorem glGeoA1_comap_lt {F L : Type} [Field F] [Field L] [Algebra F L] (σ : L ≃ₐ[F] L)
    (W : ValuationSubring L) (y : L) :
    (W.comap (σ.symm : L →+* L)).valuation y < 1 ↔ W.valuation (σ.symm y) < 1 := by
  rw [glGeoA1_lt_iff, glGeoA1_lt_iff, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  simp only [RingHom.coe_coe, map_inv₀, ne_eq, map_eq_zero_iff _ σ.symm.injective]

theorem glGeoA1_conj {F L : Type} [Field F] [Field L] [Algebra F L] (σ τ : L ≃ₐ[F] L)
    (W : ValuationSubring L) :
    τ ∈ inertiaSet F L (W.comap (σ.symm : L →+* L)) ↔ σ.symm * τ * σ ∈ inertiaSet F L W := by
  simp only [inertiaSet, Set.mem_setOf_eq, ValuationSubring.mem_comap, glGeoA1_comap_lt,
    RingHom.coe_coe, AlgEquiv.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b => ?_, fun b hb => ?_⟩
    · simpa using h1 (σ b)
    · have := h2 (σ b) (by simpa using hb)
      simpa [map_sub] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · have := h1 (σ.symm a)
      simpa using this
    · have := h2 (σ.symm a) ha
      simpa [map_sub] using this

end G
end PadicSections
