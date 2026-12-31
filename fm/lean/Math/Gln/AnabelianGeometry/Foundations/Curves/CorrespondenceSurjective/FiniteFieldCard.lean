import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldCardPower

variable {p : ℕ} [hp : Fact p.Prime]

theorem card_pow_eq {L : Type} [Field L] [Finite L] [CharP L p] {n : ℕ}
    (h : ∀ z : L, z ^ (p ^ n) = z) : ∃ k : ℕ, Nat.card L ^ k = p ^ n := by
  classical
  letI : Fintype L := Fintype.ofFinite L
  obtain ⟨d, -, hd⟩ := FiniteField.card L p
  have hdvd : p ^ (d : ℕ) - 1 ∣ p ^ n - 1 := by
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Lˣ)
    have hord : orderOf γ = Fintype.card Lˣ := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card]
    rw [Fintype.card_units, hd] at hord
    rw [← hord]
    apply orderOf_dvd_of_pow_eq_one
    ext
    have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    have h1 := h (γ : L)
    rw [← pow_sub_one_mul hpn] at h1
    have h0 : (γ : L) ≠ 0 := γ.ne_zero
    have h2 : (γ : L) ^ (p ^ n - 1) = 1 := by
      have := mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)
      exact this
    simpa using h2
  have hg := Nat.pow_sub_one_gcd_pow_sub_one p d n
  rw [Nat.gcd_eq_left hdvd] at hg
  have h1 := Nat.one_le_pow (d : ℕ) p hp.out.pos
  have h2 := Nat.one_le_pow (Nat.gcd d n) p hp.out.pos
  have heq : p ^ (d : ℕ) = p ^ (Nat.gcd d n) := by omega
  have hdg := Nat.pow_right_injective hp.out.two_le heq
  obtain ⟨k, hk⟩ : (d : ℕ) ∣ n := by
    rw [hdg]
    exact Nat.gcd_dvd_right _ _
  refine ⟨k, ?_⟩
  rw [Nat.card_eq_fintype_card, hd, ← pow_mul, ← hk]

end FiniteFieldCardPower
end G
end PadicSections

end
