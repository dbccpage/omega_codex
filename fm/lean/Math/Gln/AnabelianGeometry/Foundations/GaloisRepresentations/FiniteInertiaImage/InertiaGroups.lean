import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Defs

namespace PadicSections
namespace G

variable {C : Type} [Field C] (w : ValuationSubring (HE.Cl C))

theorem valuation_lt_one_iff_mem_and_inv_notMem₆ (y : HE.Cl C) : w.valuation y < 1 ↔ y ∈ w ∧ (y ≠ 0 → y⁻¹ ∉ w) := by
  constructor
  · intro h
    refine ⟨(w.valuation_le_one_iff y).1 h.le, fun hy hinv => ?_⟩
    have h1 := (w.valuation_le_one_iff _).2 hinv
    rw [map_inv₀] at h1
    have h2 : (1 : w.ValueGroup) ≤ w.valuation y := by
      have hv : w.valuation y ≠ 0 := by simpa using hy
      rwa [inv_le_one₀ (zero_lt_iff.2 hv)] at h1
    exact absurd h (not_lt.2 h2)
  · rintro ⟨hy, hinv⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · have hle := (w.valuation_le_one_iff y).2 hy
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso; apply hinv hy0
        rw [← w.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuation_galois_apply_lt_one_iff_of_stabilizes (g : HE.GK C) (hg : ∀ a, g a ∈ w ↔ a ∈ w) (y : HE.Cl C) :
    w.valuation (g y) < 1 ↔ w.valuation y < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₆, valuation_lt_one_iff_mem_and_inv_notMem₆, hg, ← map_inv₀, hg]
  simp

theorem inv_apply_mem_iff_of_stabilizes (g : HE.GK C) (hg : ∀ a, g a ∈ w ↔ a ∈ w) (a : HE.Cl C) :
    g⁻¹ a ∈ w ↔ a ∈ w := by
  rw [← hg]; simp

def inertiaSubgroupAt : Subgroup (HE.GK C) where
  carrier := {g | HE.InertAt g w}
  one_mem' := ⟨fun a => Iff.rfl, fun a _ => by simp⟩
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨fun a => by simp [AlgEquiv.mul_apply, hg1, hh1], fun a ha => ?_⟩
    have hha : h a ∈ w := (hh1 a).2 ha
    have : (g * h) a - a = (g (h a) - h a) + (h a - a) := by simp [AlgEquiv.mul_apply]
    rw [this]
    exact Valuation.map_add_lt _ (hg2 _ hha) (hh2 a ha)
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    refine ⟨inv_apply_mem_iff_of_stabilizes w g hg1, fun a ha => ?_⟩
    have hb : g⁻¹ a ∈ w := (inv_apply_mem_iff_of_stabilizes w g hg1 a).2 ha
    have h := hg2 _ hb
    have e : g (g⁻¹ a) = a := by simp
    rw [e] at h
    rw [← Valuation.map_neg]; simpa using h

def wildInertiaSubgroupAt : Subgroup (HE.GK C) where
  carrier := {g | IsWildInertia g w}
  one_mem' := ⟨(inertiaSubgroupAt w).one_mem, fun a ha => by simp [mul_inv_cancel₀ ha]⟩
  mul_mem' := by
    rintro g h ⟨hgI, hg⟩ ⟨hhI, hh⟩
    refine ⟨(inertiaSubgroupAt w).mul_mem hgI hhI, fun a ha => ?_⟩
    have hha : h a ≠ 0 := by simpa using ha
    set x := g (h a) * (h a)⁻¹
    set y := h a * a⁻¹
    have hx : w.valuation (x - 1) < 1 := hg _ hha
    have hy : w.valuation (y - 1) < 1 := hh _ ha
    have hy1 : w.valuation y = 1 := by
      have : y = (y - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by simpa using hy), map_one]
    have : (g * h) a * a⁻¹ - 1 = (x - 1) * y + (y - 1) := by
      simp only [AlgEquiv.mul_apply, x, y]; field_simp; ring
    rw [this]
    refine Valuation.map_add_lt _ ?_ hy
    rw [map_mul, hy1, mul_one]; exact hx
  inv_mem' := by
    rintro g ⟨hgI, hg⟩
    refine ⟨(inertiaSubgroupAt w).inv_mem hgI, fun a ha => ?_⟩
    set b := g⁻¹ a
    have hb : b ≠ 0 := by simpa [b] using ha
    have hgb : g b = a := by simp [b]
    have h1 := hg b hb
    rw [hgb] at h1
    set x := a * b⁻¹
    have hx1 : w.valuation x = 1 := by
      have : x = (x - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by simpa using h1), map_one]
    have : b * a⁻¹ - 1 = -((x - 1) * x⁻¹) := by
      simp only [x]; field_simp; ring
    rw [this, Valuation.map_neg, map_mul, map_inv₀, hx1, inv_one, mul_one]; exact h1

theorem conj_mem_wildInertiaSubgroupAt (g : HE.GK C) (hg : g ∈ inertiaSubgroupAt w) (π : HE.GK C) (hπ : π ∈ wildInertiaSubgroupAt w) :
    g * π * g⁻¹ ∈ wildInertiaSubgroupAt w := by
  refine ⟨(inertiaSubgroupAt w).mul_mem ((inertiaSubgroupAt w).mul_mem hg hπ.1) ((inertiaSubgroupAt w).inv_mem hg),
    fun a ha => ?_⟩
  set b := g⁻¹ a
  have hb : b ≠ 0 := by simpa [b] using ha
  have hgb : g b = a := by simp [b]
  have h1 := hπ.2 b hb
  have : (g * π * g⁻¹) a * a⁻¹ - 1 = g (π b * b⁻¹ - 1) := by
    simp only [AlgEquiv.mul_apply, map_sub, map_mul, map_inv₀, map_one]
    rw [hgb]
  rw [this, valuation_galois_apply_lt_one_iff_of_stabilizes w g hg.1]; exact h1

end G
end PadicSections
