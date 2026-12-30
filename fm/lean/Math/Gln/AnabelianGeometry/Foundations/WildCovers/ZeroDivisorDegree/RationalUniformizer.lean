import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.RationalFunctionValues

namespace PadicSections
namespace Y
open PadicSections.B Polynomial

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem ratFunc_valuation_le_at_zero {x : F} (hx0 : x ≠ 0) {a : F} (ha : a ∈ IntermediateField.adjoin K ({x} : Set F))
    (W : HPlace K F) (hW : W.1.valuation x < 1) (haW : W.1.valuation a < 1) :
    W.1.valuation a ≤ W.1.valuation x := by
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_le
  obtain ⟨n, c, h⟩ := ratFunc_valuation_eq_zpow_at_zeros hx0 ha ha0
  obtain ⟨h1, -⟩ := h W hW
  have hv0 : W.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  rw [h1] at haW ⊢
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast] at haW ⊢
    cases m with
    | zero => rw [pow_zero] at haW; exact absurd haW (lt_irrefl _)
    | succ m => rw [pow_succ]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hW.le)
  · exfalso
    rw [zpow_negSucc] at haW
    have : W.1.valuation x ^ (m + 1) < 1 := pow_lt_one₀ zero_le hW (Nat.succ_ne_zero m)
    have h5 : 1 < (W.1.valuation x ^ (m + 1))⁻¹ :=
      one_lt_inv_iff₀.2 ⟨pow_pos (zero_lt_iff.2 hv0) _, this⟩
    exact absurd (h5.trans haW) (lt_irrefl _)

theorem ratFunc_exists_const_residue_at_zero {x : F} (hx0 : x ≠ 0) {a : F} (ha : a ∈ IntermediateField.adjoin K ({x} : Set F))
    (W : HPlace K F) (hW : W.1.valuation x < 1) (haW : W.1.valuation a ≤ 1) :
    ∃ c : K, W.1.valuation (a - algebraMap K F c) < 1 := by
  by_cases ha0 : a = 0
  · exact ⟨0, by rw [ha0, map_zero, sub_zero, map_zero]; exact zero_lt_one⟩
  obtain ⟨n, c, h⟩ := ratFunc_valuation_eq_zpow_at_zeros hx0 ha ha0
  obtain ⟨h1, h2⟩ := h W hW
  have hv0 : W.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  rcases n with m | m
  · cases m with
    | zero => exact ⟨c, by simpa using h2⟩
    | succ m =>
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, h1, Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_lt_one₀ zero_le hW (Nat.succ_ne_zero m)
  · exfalso
    rw [h1, zpow_negSucc] at haW
    have : W.1.valuation x ^ (m + 1) < 1 := pow_lt_one₀ zero_le hW (Nat.succ_ne_zero m)
    have h5 : 1 < (W.1.valuation x ^ (m + 1))⁻¹ :=
      one_lt_inv_iff₀.2 ⟨pow_pos (zero_lt_iff.2 hv0) _, this⟩
    exact absurd (h5.trans_le haW) (lt_irrefl _)

end
end Y
end PadicSections
