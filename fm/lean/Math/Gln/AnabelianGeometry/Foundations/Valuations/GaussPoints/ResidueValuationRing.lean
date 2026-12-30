import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ExtensionComparison

noncomputable section

namespace PadicSections
namespace G

theorem mem_of_le_of_valuation_lt_one {F : Type} [Field F] (u W : ValuationSubring F) (hle : u ≤ W)
    (x : F) (hx : W.valuation x < 1) : x ∈ u := by
  rcases (valuation_lt_one_iff_mem_and_inv_not_mem₃ W x).1 hx with rfl | ⟨_, hxi⟩
  · exact u.zero_mem
  · exact (u.mem_or_inv_mem x).resolve_right (fun h => hxi (hle h))

theorem inv_mem_of_residue_ne_zero {F : Type} [Field F] (W : ValuationSubring F) (a : W)
    (ha : IsLocalRing.residue W a ≠ 0) : (a : F)⁻¹ ∈ W := by
  have h1 := (ValuationSubring.valuation_eq_one_iff W a).1 ((IsLocalRing.residue_ne_zero_iff_isUnit a).1 ha)
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]

theorem residue_inv_of_residue_ne_zero {F : Type} [Field F] (W : ValuationSubring F) (a : W)
    (ha : IsLocalRing.residue W a ≠ 0) :
    IsLocalRing.residue W ⟨(a : F)⁻¹, inv_mem_of_residue_ne_zero W a ha⟩ = (IsLocalRing.residue W a)⁻¹ := by
  have ha0 : (a : F) ≠ 0 := by
    intro h; apply ha; have : a = 0 := Subtype.ext h
    rw [this, map_zero]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul]
  have : (⟨(a : F)⁻¹, inv_mem_of_residue_ne_zero W a ha⟩ : W) * a = 1 := Subtype.ext (inv_mul_cancel₀ ha0)
  rw [this, map_one]

def ResidueImageValuationSubring {F : Type} [Field F] (u W : ValuationSubring F) :
    ValuationSubring (IsLocalRing.ResidueField W) where
  toSubring := (u.toSubring.comap W.subtype).map (IsLocalRing.residue W)
  mem_or_inv_mem' := by
    intro y
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    by_cases hy : IsLocalRing.residue W a = 0
    · left; rw [hy]; exact Subring.zero_mem _
    rcases u.mem_or_inv_mem (a : F) with h | h
    · left; exact Subring.mem_map.2 ⟨a, h, rfl⟩
    · right
      rw [← residue_inv_of_residue_ne_zero W a hy]
      exact Subring.mem_map.2 ⟨_, h, rfl⟩

theorem residue_mem_residueImageValuationSubring_iff {F : Type} [Field F] (u W : ValuationSubring F) (hle : u ≤ W) (a : W) :
    IsLocalRing.residue W a ∈ ResidueImageValuationSubring u W ↔ (a : F) ∈ u := by
  constructor
  · intro h
    obtain ⟨b, hb, hab⟩ := Subring.mem_map.1 h
    have hb' : (b : F) ∈ u := hb
    have hm : a - b ∈ IsLocalRing.maximalIdeal W := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hab, sub_self]
    have hv := (ValuationSubring.valuation_lt_one_iff W (a - b)).1 hm
    have hu := mem_of_le_of_valuation_lt_one u W hle _ hv
    have : (a : F) = ((a - b : W) : F) + b := by push_cast; ring
    rw [this]
    exact add_mem hu hb'
  · intro h
    exact Subring.mem_map.2 ⟨a, h, rfl⟩

end G
end PadicSections
