import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Statement

noncomputable section

namespace PadicSections
namespace H

open B

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_eq_of_isUnif₂₁ {W : HPlace K F} {t t' : F} (ht : IsUnif W t) (ht' : IsUnif W t') :
    W.1.valuation t = W.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem valuation_pos_of_isUnif₉ {W : HPlace K F} {t : F} (ht : IsUnif W t) :
    0 < W.1.valuation t := by
  have hex : ∃ a : F, a ∉ W.1 := by
    by_contra hc
    push Not at hc
    exact W.2.2 (top_unique fun a _ => hc a)
  obtain ⟨a, ha⟩ := hex
  have ha0 : a ≠ 0 := fun h => ha (h ▸ W.1.zero_mem)
  have hva : 1 < W.1.valuation a := by
    by_contra h
    push Not at h
    exact ha ((W.1.valuation_le_one_iff a).1 h)
  have hinv : W.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hva
  have hpos : 0 < W.1.valuation a⁻¹ := by
    rw [map_inv₀]; exact inv_pos.2 (lt_trans zero_lt_one hva)
  exact lt_of_lt_of_le hpos (ht.2 _ hinv)

theorem valuation_inv_one_add_pow_sub_one_lt (V : HPlace K F) (u : F) (hu : V.1.valuation u < 1) (s : ℕ) (hs : 1 ≤ s) :
    V.1.valuation ((1 + u ^ s)⁻¹ - 1) < 1 := by
  have hus : V.1.valuation (u ^ s) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le hu (by omega)
  have h1 : V.1.valuation (1 + u ^ s) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one])]; exact map_one _
  have hne : 1 + u ^ s ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  have e : (1 + u ^ s)⁻¹ - 1 = -(u ^ s) * (1 + u ^ s)⁻¹ := by
    field_simp; ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact hus

end
end H
end PadicSections
