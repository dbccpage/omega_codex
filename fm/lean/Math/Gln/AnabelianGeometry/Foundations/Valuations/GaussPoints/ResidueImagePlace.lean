import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerDefs

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {F : Type} [Field F]

def residueImageSubring (W u : ValuationSubring F) : Subring (IsLocalRing.ResidueField W) :=
  (u.toSubring.comap W.subtype).map (IsLocalRing.residue W)

theorem mem_of_le_of_mem_maximalIdeal (W u : ValuationSubring F) (hu : u ≤ W) (a : W)
    (ha : a ∈ IsLocalRing.maximalIdeal W) : (a : F) ∈ u := by
  by_contra h
  have h1 : (a : F)⁻¹ ∈ u := (u.mem_or_inv_mem (a : F)).resolve_left h
  have h2 : (a : F)⁻¹ ∈ W := hu h1
  have ha0 : (a : F) ≠ 0 := fun h0 => h (by rw [h0]; exact u.zero_mem)
  have hunit : IsUnit a := isUnit_iff_exists_inv.2 ⟨⟨_, h2⟩, Subtype.ext (by simp [ha0])⟩
  exact (IsLocalRing.mem_maximalIdeal a).1 ha hunit

theorem residue_mem_residueImageSubring_iff (W u : ValuationSubring F) (hu : u ≤ W) (a : W) :
    IsLocalRing.residue W a ∈ residueImageSubring W u ↔ (a : F) ∈ u := by
  constructor
  · rintro ⟨b, hb, hba⟩
    have hd : a - b ∈ IsLocalRing.maximalIdeal W := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hba, sub_self]
    have := mem_of_le_of_mem_maximalIdeal W u hu _ hd
    have e : (a : F) = ((a - b : W) : F) + (b : F) := by push_cast; ring
    rw [e]; exact add_mem this hb
  · intro h; exact ⟨a, h, rfl⟩

def residueImageValuationRing (W u : ValuationSubring F) (hu : u ≤ W) :
    ValuationSubring (IsLocalRing.ResidueField W) where
  toSubring := residueImageSubring W u
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    by_cases h : (a : F) ∈ u
    · exact Or.inl ((residue_mem_residueImageSubring_iff W u hu a).2 h)
    right
    by_cases hm : a ∈ IsLocalRing.maximalIdeal W
    · rw [(IsLocalRing.residue_eq_zero_iff a).2 hm, inv_zero]; exact (residueImageSubring W u).zero_mem
    have h1 : (a : F)⁻¹ ∈ u := (u.mem_or_inv_mem (a : F)).resolve_left h
    have ha0 : (a : F) ≠ 0 := fun h0 => h (by rw [h0]; exact u.zero_mem)
    have e : a * ⟨_, hu h1⟩ = 1 := Subtype.ext (by simp [ha0])
    have e2 : (IsLocalRing.residue W a)⁻¹ = IsLocalRing.residue W ⟨_, hu h1⟩ := by
      apply inv_eq_of_mul_eq_one_right; rw [← map_mul, e, map_one]
    rw [e2]; exact (residue_mem_residueImageSubring_iff W u hu _).2 h1

theorem residueImageValuationRing_mem (W u : ValuationSubring F) (hu : u ≤ W) (a : W) :
    IsLocalRing.residue W a ∈ residueImageValuationRing W u hu ↔ (a : F) ∈ u :=
  residue_mem_residueImageSubring_iff W u hu a

theorem residueImageValuationRing_ne_top (W u : ValuationSubring F) (hu : u < W) :
    residueImageValuationRing W u hu.le ≠ ⊤ := by
  intro htop
  obtain ⟨a, haW, hau⟩ := SetLike.exists_of_lt hu
  have : IsLocalRing.residue W ⟨a, haW⟩ ∈ residueImageValuationRing W u hu.le := by
    rw [htop]; exact ValuationSubring.mem_top _
  exact hau ((residueImageValuationRing_mem W u hu.le _).1 this)

theorem residueImageValuationRing_valuation_residue_lt_one (W u : ValuationSubring F) (hu : u ≤ W) (a : F)
    (ha : u.valuation a < 1) :
    ∃ h : a ∈ W, (residueImageValuationRing W u hu).valuation (IsLocalRing.residue W ⟨a, h⟩) < 1 := by
  have hau : a ∈ u := (u.valuation_le_one_iff a).1 ha.le
  refine ⟨hu hau, ?_⟩
  set V := residueImageValuationRing W u hu
  set x := IsLocalRing.residue W ⟨a, hu hau⟩
  have hxV : x ∈ V := (residueImageValuationRing_mem W u hu _).2 hau
  by_contra hlt
  have hx1 : V.valuation x = 1 := le_antisymm ((V.valuation_le_one_iff x).2 hxV) (not_lt.1 hlt)
  have hx0 : x ≠ 0 := by intro h0; rw [h0, map_zero] at hx1; exact zero_ne_one hx1
  have hxi : x⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, hx1, inv_one]
  have hnm : (⟨a, hu hau⟩ : W) ∉ IsLocalRing.maximalIdeal W := by
    intro hm; exact hx0 ((IsLocalRing.residue_eq_zero_iff _).2 hm)
  have ha0 : a ≠ 0 := by
    intro h0; apply hnm; have : (⟨a, hu hau⟩ : W) = 0 := Subtype.ext h0
    rw [this]; exact Ideal.zero_mem _
  obtain ⟨w, hw⟩ := (isUnit_iff_exists_inv.1
    (by by_contra hn; exact hnm ((IsLocalRing.mem_maximalIdeal _).2 hn) : IsUnit (⟨a, hu hau⟩ : W)))
  have hwv : (w : F) = a⁻¹ := by
    have := congrArg Subtype.val hw; simp at this
    exact eq_inv_of_mul_eq_one_right this
  have e2 : x⁻¹ = IsLocalRing.residue W w := by
    apply inv_eq_of_mul_eq_one_right; rw [← map_mul, hw, map_one]
  rw [e2] at hxi
  have hwu : (w : F) ∈ u := (residueImageValuationRing_mem W u hu _).1 hxi
  rw [hwv] at hwu
  have h1 : u.valuation a⁻¹ ≤ 1 := (u.valuation_le_one_iff _).2 hwu
  have : (1 : _) ≤ u.valuation a := by
    have hm : u.valuation a * u.valuation a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
    calc (1 : _) = u.valuation a * u.valuation a⁻¹ := hm.symm
      _ ≤ u.valuation a * 1 := by gcongr
      _ = u.valuation a := mul_one _
  exact absurd ha (not_lt.2 this)

end

end G
end PadicSections
