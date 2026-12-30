import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Character
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Defs

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}

theorem isWildInertia_pow_inv_mul_frobenius_conj {g φ : HE.GK K} {q : ℕ} (hgk : ∀ x, g x ∈ u ↔ x ∈ u)
    (hgi : ∀ x ∈ u, u.valuation (g x - x) < 1) (hφk : ∀ x, φ x ∈ u ↔ x ∈ u)
    (hφ : ∀ x ∈ u, u.valuation (φ x - x ^ q) < 1) :
    IsWildInertia ((g ^ q)⁻¹ * (φ * g * φ⁻¹)) u := by
  have hk : ∀ x, ((g ^ q)⁻¹ * (φ * g * φ⁻¹)) x ∈ u ↔ x ∈ u :=
    mul_apply_mem_valuationSubring_iff (inv_apply_mem_valuationSubring_iff (pow_apply_mem_valuationSubring_iff hgk q))
      (mul_apply_mem_valuationSubring_iff (mul_apply_mem_valuationSubring_iff hφk hgk) (inv_apply_mem_valuationSubring_iff hφk))
  have ratio : ∀ a : HE.Cl K, a ≠ 0 →
      u.valuation (((g ^ q)⁻¹ * (φ * g * φ⁻¹)) a / a - 1) < 1 := by
    intro a ha
    set e := ((g ^ q)⁻¹ * (φ * g * φ⁻¹)) a with he_def
    have he0 : e ≠ 0 := by
      intro h0; apply ha
      exact (map_eq_zero_iff _ ((g ^ q)⁻¹ * (φ * g * φ⁻¹)).injective).1 h0
    have hve : u.valuation e = u.valuation a := valuation_galois_apply_eq_of_stabilizes hk a
    set b := φ⁻¹ a with hb_def
    have hb0 : b ≠ 0 := by
      intro h0; apply ha; exact (map_eq_zero_iff _ (φ⁻¹).injective).1 h0
    have hvb : u.valuation b = u.valuation a := valuation_galois_apply_eq_of_stabilizes (inv_apply_mem_valuationSubring_iff hφk) a
    have hx1 : u.valuation (g a / a) = 1 := valuation_galois_apply_div_eq_one hgk ha
    have hy1 : u.valuation (g b / b) = 1 := valuation_galois_apply_div_eq_one hgk hb0
    have hyx : u.valuation (g b / b - g a / a) < 1 := valuation_ratio_sub_ratio_lt_one hgk hgi ha hvb
    have hφy : u.valuation (φ (g b / b) - (g b / b) ^ q) < 1 :=
      hφ _ ((u.valuation_le_one_iff _).1 hy1.le)
    have hyq : u.valuation ((g b / b) ^ q - (g a / a) ^ q) < 1 :=
      valuation_pow_sub_pow_lt_one₉ hy1.le hx1.le hyx q
    have hU : u.valuation ((g a / a) ^ q) = 1 := by rw [map_pow, hx1, one_pow]
    have hP : u.valuation (φ (g b / b) - (g a / a) ^ q) < 1 := by
      have e1 : φ (g b / b) - (g a / a) ^ q =
          (φ (g b / b) - (g b / b) ^ q) + ((g b / b) ^ q - (g a / a) ^ q) := by ring
      rw [e1]; exact Valuation.map_add_lt _ hφy hyq
    have hhe : (g ^ q) e = φ (g b / b) * a := by
      have h1 : (g ^ q) e = φ (g b) := by
        rw [he_def, ← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul,
          AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      have h2 : φ b = a := by
        rw [hb_def, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rw [h1, map_div₀, h2, div_mul_cancel₀ _ ha]
    have hIII : u.valuation ((g ^ q) e / e - (g e / e) ^ q) < 1 :=
      valuation_pow_apply_div_sub_pow_lt_one hgk hgi he0 q
    have hxe : u.valuation (g e / e - g a / a) < 1 := valuation_ratio_sub_ratio_lt_one hgk hgi ha hve
    have hxeq : u.valuation ((g e / e) ^ q - (g a / a) ^ q) < 1 :=
      valuation_pow_sub_pow_lt_one₉ (valuation_galois_apply_div_eq_one hgk he0).le hx1.le hxe q
    have hQ : u.valuation (φ (g b / b) * (a / e) - (g a / a) ^ q) < 1 := by
      have e2 : φ (g b / b) * (a / e) - (g a / a) ^ q =
          ((g ^ q) e / e - (g e / e) ^ q) + ((g e / e) ^ q - (g a / a) ^ q) := by
        rw [hhe, mul_div_assoc]; ring
      rw [e2]; exact Valuation.map_add_lt _ hIII hxeq
    have hPv : u.valuation (φ (g b / b)) = 1 := valuation_eq_one_of_sub_lt_one hU hP
    have hr : u.valuation (a / e) = 1 := by
      rw [map_div₀, hve, div_self ((Valuation.ne_zero_iff _).2 ha)]
    have hr1 : u.valuation (a / e - 1) < 1 := by
      have e3 : φ (g b / b) * (a / e - 1) =
          (φ (g b / b) * (a / e) - (g a / a) ^ q) - (φ (g b / b) - (g a / a) ^ q) := by ring
      have h3 : u.valuation (φ (g b / b) * (a / e - 1)) < 1 := by
        rw [e3]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hQ hP)
      rwa [map_mul, hPv, one_mul] at h3
    have h4 : u.valuation (1 - a / e) < 1 := by
      rw [← Valuation.map_neg, neg_sub]; exact hr1
    have h5 := valuation_div_sub_one_lt_one hr h4
    rwa [one_div_div] at h5
  refine ⟨⟨hk, fun a ha => ?_⟩, fun a ha => ?_⟩
  · by_cases h0 : a = 0
    · rw [h0, map_zero, sub_zero, map_zero]; exact zero_lt_one
    · have e4 : ((g ^ q)⁻¹ * (φ * g * φ⁻¹)) a - a =
          a * (((g ^ q)⁻¹ * (φ * g * φ⁻¹)) a / a - 1) := by
        field_simp
      rw [e4, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((u.valuation_le_one_iff a).2 ha))
        (ratio a h0)
  · rw [← div_eq_mul_inv]; exact ratio a ha

end G
end PadicSections
