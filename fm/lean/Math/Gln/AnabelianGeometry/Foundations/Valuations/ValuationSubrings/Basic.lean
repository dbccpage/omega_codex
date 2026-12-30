import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.GaussContraction

noncomputable section

namespace PadicSections
namespace G
namespace ValuationSubringComap

open TowerReductionStatements PointFromGoodReduction Polynomial

theorem lt_one_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ V) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h0 : V.valuation x ≠ 0 := by simpa using hx
    rw [← V.valuation_le_one_iff, map_inv₀]
    constructor
    · intro h; right; intro h'
      have := (inv_le_one₀ (zero_lt_iff.mpr h0)).mp h'
      exact absurd h (not_lt.mpr this)
    · rintro (h | h)
      · exact absurd h hx
      · by_contra h'
        exact h ((inv_le_one₀ (zero_lt_iff.mpr h0)).mpr (not_lt.mp h'))

theorem comap_lt_one {F T : Type} [Field F] [Field T] (f : F →+* T) (V : ValuationSubring T) (x : F) :
    (V.comap f).valuation x < 1 ↔ V.valuation (f x) < 1 := by
  rw [lt_one_iff, lt_one_iff, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem eq_one_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x = 1 ↔ (x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V) := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h
    refine ⟨fun hx => by simp [hx] at h, by simp [h], by simp [h]⟩
  · rintro ⟨hx, h1, h2⟩
    have h0 : V.valuation x ≠ 0 := by simpa using hx
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h2)

theorem comap_eq_one {F T : Type} [Field F] [Field T] (f : F →+* T) (V : ValuationSubring T) (x : F) :
    (V.comap f).valuation x = 1 ↔ V.valuation (f x) = 1 := by
  rw [eq_one_iff, eq_one_iff, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    ne_eq, ne_eq, map_eq_zero]

variable {K : Type} [Field K] {L : Type} [Field L] [Algebra (HE.Cl K) L]

theorem gaussL_transfer {O : Type} [Field O] (Wt : ValuationSubring O) (g₁ g₂ : L →+* O)
    (u : ValuationSubring (HE.Cl K)) (t : L)
    (hc : ∀ c : HE.Cl K, g₂ (algebraMap _ L c) = g₁ (algebraMap _ L c)) (ht : g₂ t = g₁ t)
    (h : GaussL u t (Wt.comap g₁)) : GaussL u t (Wt.comap g₂) := by
  have hc' : g₂.comp (algebraMap (HE.Cl K) L) = g₁.comp (algebraMap (HE.Cl K) L) :=
    RingHom.ext hc
  refine ⟨fun c => ?_, fun f hf hf1 => ?_⟩
  · rw [ValuationSubring.mem_comap, hc c, ← ValuationSubring.mem_comap]; exact h.1 c
  · rw [comap_eq_one, Polynomial.hom_eval₂, hc', ht, ← Polynomial.hom_eval₂, ← comap_eq_one]
    exact h.2 f hf hf1

end ValuationSubringComap
end G
end PadicSections
