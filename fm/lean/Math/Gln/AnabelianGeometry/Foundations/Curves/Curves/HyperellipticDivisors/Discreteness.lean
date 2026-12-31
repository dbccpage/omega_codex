import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.ValuationsAtPlace

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

theorem zpow_inj_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : γ ≠ 0)
    (h1 : γ < 1) {a b : ℤ} (h : γ ^ a = γ ^ b) : a = b := by
  have key : ∀ n : ℕ, γ ^ (n + 1) < 1 := fun n => by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h1.le) ih
  have e1 : γ ^ (b - a) = 1 := by rw [zpow_sub₀ h0, ← h, div_self (zpow_ne_zero _ h0)]
  have e2 : γ ^ (a - b) = 1 := by rw [zpow_sub₀ h0, h, div_self (zpow_ne_zero _ h0)]
  rcases lt_trichotomy a b with hab | hab | hab
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, b - a = ((n + 1 : ℕ) : ℤ) := ⟨(b - a - 1).toNat, by omega⟩
    rw [hn, zpow_natCast] at e1
    exact absurd e1 (key n).ne
  · exact hab
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, a - b = ((n + 1 : ℕ) : ℤ) := ⟨(a - b - 1).toNat, by omega⟩
    rw [hn, zpow_natCast] at e2
    exact absurd e2 (key n).ne

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem unif_zpow_inj (V : B.HPlace K F) {t : F} (ht : B.IsUnif V t) {a b : ℤ}
    (h : V.1.valuation t ^ a = V.1.valuation t ^ b) : a = b :=
  zpow_inj_of_lt_one (B.Voc_unif_ne_zero V ht) ht.1 h

theorem pow_of_mul (V : B.HPlace K F) {t : F} (ht : B.IsUnif V t) : ∀ (m : ℕ) (z z' : F),
    V.1.valuation z ≤ 1 → V.1.valuation z' ≤ 1 →
    V.1.valuation z * V.1.valuation z' = V.1.valuation t ^ m →
    ∃ k ≤ m, V.1.valuation z = V.1.valuation t ^ k := by
  intro m
  induction m with
  | zero =>
    intro z z' hz hz' h
    refine ⟨0, le_rfl, ?_⟩
    rw [pow_zero] at h ⊢
    refine le_antisymm hz ?_
    calc (1 : _) = _ := h.symm
      _ ≤ V.1.valuation z := mul_le_of_le_one_right' hz'
  | succ m ih =>
    intro z z' hz hz' h
    rcases hz.lt_or_eq with hlt | heq
    · have hle := ht.2 z hlt
      have ht0 := B.Voc_unif_ne_zero V ht
      have hpos : 0 < V.1.valuation t := zero_lt_iff.2 ht0
      obtain ⟨k, hk, hk'⟩ := ih (z / t) z' (by rw [map_div₀]; exact (div_le_one₀ hpos).2 hle) hz'
        (by rw [map_div₀, div_mul_eq_mul_div, h, pow_succ, mul_div_cancel_right₀ _ ht0])
      refine ⟨k + 1, by omega, ?_⟩
      rw [pow_succ, ← hk', map_div₀, div_mul_cancel₀ _ ht0]
    · exact ⟨0, by omega, by rw [heq, pow_zero]⟩

end HyperellipticPrincipalDivisors
end K
end PadicSections
