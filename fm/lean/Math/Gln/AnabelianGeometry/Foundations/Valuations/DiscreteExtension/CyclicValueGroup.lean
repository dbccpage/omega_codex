import Mathlib

namespace PadicSections
namespace G

theorem valueGroup_pow_left_injective₂ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ}
    {N : ℕ} (hN : N ≠ 0) (h : a ^ N = b ^ N) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hab zero_le hN))
  · exact hab
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hab zero_le hN))

theorem exists_generator_of_pow_eq_zpow {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (P : Γ → Prop)
    (hmul : ∀ a b, P a → P b → P (a * b)) (hinv : ∀ a, P a → P a⁻¹) (hnz : ∀ a, P a → a ≠ 0)
    (γ0 : Γ) (hP0 : P γ0) (hlt : γ0 < 1) (N : ℕ) (hN : 1 ≤ N)
    (hk : ∀ g, P g → ∃ k : ℤ, g ^ N = γ0 ^ k) :
    ∃ τ, P τ ∧ τ < 1 ∧ ∀ g, P g → ∃ n : ℤ, g = τ ^ n := by
  have h0 : γ0 ≠ 0 := hnz _ hP0
  have hN0 : N ≠ 0 := by omega
  have hzp : ∀ a, P a → ∀ n : ℤ, P (a ^ n) := by
    intro a ha n
    have hnat : ∀ m : ℕ, P (a ^ m) := by
      intro m
      induction m with
      | zero =>
          have := hmul a a⁻¹ ha (hinv a ha)
          rw [pow_zero]; rwa [mul_inv_cancel₀ (hnz a ha)] at this
      | succ m ih => rw [pow_succ]; exact hmul _ _ ih ha
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact hnat m
    · rw [zpow_neg, zpow_natCast]; exact hinv _ (hnat m)
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ g, P g ∧ g ^ N = γ0 ^ (d : ℤ) :=
    ⟨N, by omega, γ0, hP0, by rw [zpow_natCast]⟩
  classical
  let d := Nat.find hex
  have hd : 0 < d ∧ ∃ g, P g ∧ g ^ N = γ0 ^ (d : ℤ) := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < d → ¬ (0 < m ∧ ∃ g, P g ∧ g ^ N = γ0 ^ (m : ℤ)) :=
    fun m hm => Nat.find_min hex hm
  obtain ⟨hdpos, τ, hτ, hτN⟩ := hd
  refine ⟨τ, hτ, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : 1 ≤ τ ^ N := one_le_pow₀ hc
    have h2 : γ0 ^ d < 1 := pow_lt_one₀ zero_le hlt (by omega)
    rw [hτN, zpow_natCast] at h1
    exact absurd h1 (not_le.2 h2)
  · intro g hg
    obtain ⟨k, hgk⟩ := hk g hg
    set q := k / (d : ℤ)
    have hr0 : 0 ≤ k % (d : ℤ) := Int.emod_nonneg _ (by omega)
    have hrd : k % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
    set h := g * τ ^ (-q) with hh
    have hPh : P h := hmul _ _ hg (hzp τ hτ _)
    have hhN : h ^ N = γ0 ^ (k % (d : ℤ)) := by
      rw [hh, mul_pow, ← zpow_natCast (τ ^ (-q)), ← zpow_mul, mul_comm (-q), zpow_mul,
        zpow_natCast, hτN, hgk, ← zpow_mul, ← zpow_add₀ h0, Int.emod_def]
      congr 1
      ring
    have hr : k % (d : ℤ) = 0 := by
      by_contra hne
      have hpos : 0 < (k % (d : ℤ)).toNat := by omega
      apply hmin _ (by omega) ⟨hpos, h, hPh, ?_⟩
      rw [hhN, Int.toNat_of_nonneg hr0]
    rw [hr, zpow_zero, ← one_pow N] at hhN
    have h1 : h = 1 := valueGroup_pow_left_injective₂ hN0 hhN
    refine ⟨q, ?_⟩
    have hτq : τ ^ (-q) ≠ 0 := zpow_ne_zero _ (hnz _ hτ)
    rw [hh] at h1
    rw [zpow_neg] at h1
    have := mul_inv_eq_one₀ (zpow_ne_zero q (hnz _ hτ)) |>.1 h1
    exact this

end G
end PadicSections
