import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem mem_valuationSubring_of_pow_eq_self₈ {M : Type} [Field M] (v : ValuationSubring M) {q : ℕ}
    (hq : 2 ≤ q) {c : M} (hc : c ^ q = c) : c ∈ v := by
  by_cases hc0 : c = 0
  · rw [hc0]; exact v.zero_mem
  have h1 : c ^ (q - 1) = 1 := by
    have : c * c ^ (q - 1) = c * 1 := by
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q), hc]
    exact mul_left_cancel₀ hc0 this
  have h2 : c * c ^ (q - 2) = 1 := by
    rw [← pow_succ', show q - 2 + 1 = q - 1 by omega, h1]
  have h3 : c = (c⁻¹) ^ (q - 2) := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h2
  rcases v.mem_or_inv_mem c with h | h
  · exact h
  · rw [h3]; exact v.pow_mem h _

theorem eq_zero_of_pow_eq_self_of_residue_eq_zero {M : Type} [Field M] (v : ValuationSubring M) {q : ℕ}
    (hq : 2 ≤ q) (c : v) (hc : c ^ q = c) (hr : IsLocalRing.residue v c = 0) : c = 0 := by
  by_contra hc0
  have hc0' : (c : M) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hcM : (c : M) ^ q = c := by rw [← SubmonoidClass.coe_pow, hc]
  have h1 : (c : M) ^ (q - 1) = 1 := by
    have : (c : M) * (c : M) ^ (q - 1) = c * 1 := by
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q), hcM]
    exact mul_left_cancel₀ hc0' this
  have h1' : c ^ (q - 1) = 1 := Subtype.ext (by rw [SubmonoidClass.coe_pow, h1]; rfl)
  have h4 : (IsLocalRing.residue v c) ^ (q - 1) = 1 := by rw [← map_pow, h1', map_one]
  rw [hr, zero_pow (by omega)] at h4
  exact zero_ne_one h4

end G
end PadicSections
