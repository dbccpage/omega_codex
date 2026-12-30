import Mathlib

namespace PadicSections
namespace G

theorem mem_of_inv_mul_mem_of_orderOf_pow {G : Type} [Group G] (σ ρ : G) (S : Subgroup G) {l b : ℕ}
    (ho : orderOf σ = l ^ (b + 1)) (hρ : ρ ∈ Subgroup.zpowers (σ ^ l)) (hd : σ⁻¹ * ρ ∈ S) :
    σ ∈ S := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hρ
  have he : σ⁻¹ * (σ ^ l) ^ k = σ ^ ((l : ℤ) * k - 1) := by
    rw [← zpow_natCast, ← zpow_mul, sub_eq_neg_add, zpow_add, zpow_neg_one]
  rw [he] at hd
  have hc : IsCoprime ((l : ℤ) * k - 1) ((l : ℤ) ^ (b + 1)) := by
    apply IsCoprime.pow_right
    exact ⟨-1, k, by ring⟩
  obtain ⟨u, v, huv⟩ := hc
  have h1 : σ ^ ((l : ℤ) ^ (b + 1)) = 1 := by
    have := pow_orderOf_eq_one σ
    rw [ho] at this
    exact_mod_cast this
  have : σ = (σ ^ ((l : ℤ) * k - 1)) ^ u := by
    calc σ = σ ^ (1 : ℤ) := (zpow_one σ).symm
      _ = σ ^ (u * ((l : ℤ) * k - 1) + v * (l : ℤ) ^ (b + 1)) := by rw [huv]
      _ = (σ ^ ((l : ℤ) * k - 1)) ^ u := by
        rw [zpow_add, mul_comm v, zpow_mul σ ((l : ℤ) ^ (b + 1)), h1, one_zpow, mul_one,
          mul_comm u, zpow_mul]
  rw [this]
  exact S.zpow_mem hd u

end G
end PadicSections
