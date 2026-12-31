import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem CRdSixC2SecResKumB2_ordKeep {M : Type} [Field M] (B : ValuationSubring M) (σ : M ≃+* M)
    (hσ : ∀ x, σ x ∈ B ↔ x ∈ B) (x y : M) :
    B.valuation x ≤ B.valuation y ↔ B.valuation (σ x) ≤ B.valuation (σ y) := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩
  have hy' : σ y ≠ 0 := by simpa using hy
  have hv : B.valuation y ≠ 0 := by simpa using hy
  have hv' : B.valuation (σ y) ≠ 0 := by simpa using hy'
  rw [← div_le_one₀ (zero_lt_iff.mpr hv), ← div_le_one₀ (zero_lt_iff.mpr hv'), ← map_div₀, ← map_div₀,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← map_div₀, hσ]

theorem CRdSixC2SecResKumB2_ltKeep {M : Type} [Field M] (B : ValuationSubring M) (σ : M ≃+* M)
    (hσ : ∀ x, σ x ∈ B ↔ x ∈ B) (x y : M) :
    B.valuation x < B.valuation y ↔ B.valuation (σ x) < B.valuation (σ y) := by
  rw [← not_le, ← not_le, CRdSixC2SecResKumB2_ordKeep B σ hσ]

theorem CRdSixC2SecResKumB2_valFix {M : Type} [Field M] (B : ValuationSubring M) (σ : M ≃+* M)
    (hσ : ∀ x, σ x ∈ B ↔ x ∈ B) (x : M) (n : ℕ) (hn : 1 ≤ n) (hx : (⇑σ)^[n] x = x) :
    B.valuation (σ x) = B.valuation x := by
  have hpow : ∀ (k : ℕ) (a b : M), B.valuation a < B.valuation b →
      B.valuation ((⇑σ)^[k] a) < B.valuation ((⇑σ)^[k] b) := by
    intro k
    induction k with
    | zero => intro a b h; simpa using h
    | succ k ih =>
      intro a b h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (CRdSixC2SecResKumB2_ltKeep B σ hσ _ _).mp (ih a b h)
  have e : ∀ k, (⇑σ)^[k + 1] x = (⇑σ)^[k] (σ x) := fun k => Function.iterate_succ_apply _ _ _
  have chain : ∀ (k : ℕ), B.valuation (σ x) < B.valuation x →
      B.valuation ((⇑σ)^[k + 1] x) < B.valuation x := by
    intro k h
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [e (k + 1)]
      exact (hpow (k + 1) _ _ h).trans ih
  have chain' : ∀ (k : ℕ), B.valuation x < B.valuation (σ x) →
      B.valuation x < B.valuation ((⇑σ)^[k + 1] x) := by
    intro k h
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [e (k + 1)]
      exact ih.trans (hpow (k + 1) _ _ h)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases lt_trichotomy (B.valuation (σ x)) (B.valuation x) with h | h | h
  · have := chain k h; rw [hx] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := chain' k h; rw [hx] at this; exact absurd this (lt_irrefl _)

end G
end PadicSections
