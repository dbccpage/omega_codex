import Mathlib

namespace PadicSections
namespace G

theorem zpow_le_self_of_zpow_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {T : Γ} (hT0 : T ≠ 0)
    {k : ℤ} (h : T ^ k < 1) (hT1 : T < 1) : T ^ k ≤ T := by
  rcases le_or_gt k 0 with hk | hk
  · exfalso
    have : T ^ k = (T ^ ((-k).toNat))⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    rw [this] at h
    have h1 : T ^ ((-k).toNat) ≤ 1 := pow_le_one₀ zero_le hT1.le
    have h2 : 1 ≤ (T ^ ((-k).toNat))⁻¹ :=
      (one_le_inv₀ (pow_pos (pos_iff_ne_zero.2 hT0) _)).2 h1
    exact absurd (lt_of_le_of_lt h2 h) (lt_irrefl _)
  · have : T ^ k = T ^ ((k - 1).toNat) * T := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add_one₀ hT0, sub_add_cancel]
    rw [this]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hT1.le)

end G
end PadicSections
