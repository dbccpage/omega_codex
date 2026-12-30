import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

namespace GrdNineDGlue

variable {L : Type} [Field L]

theorem val_one {V : ValuationSubring L} {x : L} (hx : x ∈ V) (hx' : x⁻¹ ∈ V) (h0 : x ≠ 0) :
    V.valuation x = 1 := by
  have h1 := (V.valuation_le_one_iff x).2 hx
  have h2 := (V.valuation_le_one_iff _).2 hx'
  have h3 : V.valuation x * V.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine le_antisymm h1 ?_
  calc (1 : V.ValueGroup) = V.valuation x * V.valuation x⁻¹ := h3.symm
    _ ≤ V.valuation x * 1 := mul_le_mul' le_rfl h2
    _ = V.valuation x := mul_one _

theorem not_mem_of_inv_lt {V : ValuationSubring L} {x : L} (h0 : x ≠ 0)
    (h : V.valuation x⁻¹ < 1) : x ∉ V := by
  intro hx
  have h1 := (V.valuation_le_one_iff x).2 hx
  have h3 : V.valuation x * V.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  have : V.valuation x * V.valuation x⁻¹ ≤ 1 * V.valuation x⁻¹ := mul_le_mul' h1 le_rfl
  rw [h3, one_mul] at this
  exact absurd (lt_of_le_of_lt this h) (lt_irrefl _)

theorem inv_not_mem_of_lt {V : ValuationSubring L} {x : L} (h0 : x ≠ 0)
    (h : V.valuation x < 1) : x⁻¹ ∉ V :=
  not_mem_of_inv_lt (inv_ne_zero h0) (by rwa [inv_inv])

theorem lt_of_inv_not_mem {V : ValuationSubring L} {x : L} (h : x⁻¹ ∉ V) :
    V.valuation x < 1 := by
  have hx : x ∈ V := (V.mem_or_inv_mem x).resolve_right h
  have h0 : x ≠ 0 := by rintro rfl; exact h (by simp)
  rcases lt_or_eq_of_le ((V.valuation_le_one_iff x).2 hx) with h1 | h1
  · exact h1
  · exfalso; apply h
    rw [← V.valuation_le_one_iff, map_inv₀, h1, inv_one]

theorem mem_of_lt_of_le {R W : ValuationSubring L} (hRW : R ≤ W) {x : L}
    (h : W.valuation x < 1) : x ∈ R := by
  by_cases h0 : x = 0
  · rw [h0]; exact R.zero_mem
  rcases R.mem_or_inv_mem x with hx | hx
  · exact hx
  · exact absurd (hRW hx) (inv_not_mem_of_lt h0 h)

theorem mem_of_pow_mem {V : ValuationSubring L} {x : L} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n ∈ V) : x ∈ V := by
  rw [← V.valuation_le_one_iff] at h ⊢
  by_contra hc
  rw [map_pow] at h
  exact absurd h (not_le.2 (one_lt_pow' (not_le.1 hc) hn))

variable {k₁ : Type} [Field k₁] [Algebra k₁ L]

theorem adm_of {O : ValuationSubring k₁} {V : ValuationSubring L}
    (h : ∀ c ∈ O, algebraMap k₁ L c ∈ V) : GrdNineDAdm O V := by
  refine ⟨h, fun c hc h1 => ?_⟩
  have h0 : c ≠ 0 := by rintro rfl; simp at h1
  have hc' : c⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  refine val_one (h c hc) ?_ ((map_ne_zero _).2 h0)
  rw [← map_inv₀]; exact h _ hc'

end GrdNineDGlue

end G
end PadicSections
