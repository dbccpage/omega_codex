import Mathlib

namespace PadicSections
namespace G

variable {Γ : Type} [Group Γ] [Finite Γ]

theorem index_eq_one_of_card_eq_mul_of_le (D H : Subgroup Γ) (e : ℕ) (hHD : H ≤ D)
    (hc : Nat.card D = Nat.card H * e) (hDH : D ≤ H) : e = 1 := by
  have hDH' : D = H := le_antisymm hDH hHD
  rw [hDH'] at hc
  have hpos : 0 < Nat.card H := Nat.card_pos
  have : Nat.card H * 1 = Nat.card H * e := by rw [mul_one]; exact hc
  exact (Nat.eq_of_mul_eq_mul_left hpos this).symm

theorem not_dvd_index_of_primePow_order_mem (p : ℕ) (hp : p.Prime) (D H : Subgroup Γ) (e : ℕ)
    (hc : Nat.card D = Nat.card H * e)
    (hpow : ∀ g ∈ D, (∃ n : ℕ, g ^ (p ^ n) = 1) → g ∈ H) : ¬ p ∣ e := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q⟩ : Nonempty (Sylow p D) := inferInstance
  have hQ := Q.card_eq_multiplicity
  obtain ⟨a, ha⟩ : ∃ a, a = (Nat.card D).factorization p := ⟨_, rfl⟩
  rw [← ha] at hQ
  have hle : (Q : Subgroup D).map D.subtype ≤ H := by
    rintro _ ⟨q, hq, rfl⟩
    refine hpow _ q.2 ⟨a, ?_⟩
    have h1 : q ^ Nat.card (Q : Subgroup D) = 1 := by
      have := pow_card_eq_one' (G := (Q : Subgroup D)) (x := ⟨q, hq⟩)
      exact congrArg Subtype.val this
    rw [hQ] at h1
    change (D.subtype q) ^ (p ^ a) = 1
    rw [← map_pow, h1, map_one]
  have hdvd : p ^ a ∣ Nat.card H := by
    have h1 := Subgroup.card_dvd_of_le hle
    rwa [Subgroup.card_map_of_injective D.subtype_injective, hQ] at h1
  intro hpe
  have hD0 : Nat.card D ≠ 0 := Nat.card_pos.ne'
  have h2 : p ^ (a + 1) ∣ Nat.card D := by
    rw [pow_succ, hc]; exact Nat.mul_dvd_mul hdvd hpe
  rw [ha] at h2
  exact Nat.pow_succ_factorization_not_dvd hD0 hp h2

end G
end PadicSections
