import Mathlib

namespace PadicSections
namespace G

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (w : ValuationSubring Ω)

theorem valuation_apply_le_iff_of_stabilizes (φ : Ω ≃ₐ[K] Ω) (hφ : ∀ a, φ a ∈ w ↔ a ∈ w) (x y : Ω) :
    w.valuation (φ x) ≤ w.valuation (φ y) ↔ w.valuation x ≤ w.valuation y := by
  have key : ∀ a b : Ω, b ≠ 0 → (w.valuation a ≤ w.valuation b ↔ a / b ∈ w) := by
    intro a b hb
    have hb' : 0 < w.valuation b := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb)
    rw [← w.valuation_le_one_iff, map_div₀, div_le_one₀ hb']
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact ⟨fun h => φ.injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  · have hy' : φ y ≠ 0 := by
      intro h; exact hy (φ.injective (by rw [h, map_zero]))
    rw [key _ _ hy, key _ _ hy', ← map_div₀, hφ]

theorem valuation_apply_lt_iff_of_stabilizes (φ : Ω ≃ₐ[K] Ω) (hφ : ∀ a, φ a ∈ w ↔ a ∈ w) (x y : Ω) :
    w.valuation (φ x) < w.valuation (φ y) ↔ w.valuation x < w.valuation y := by
  rw [← not_le, ← not_le, valuation_apply_le_iff_of_stabilizes w φ hφ]

theorem pres_pow (φ : Ω ≃ₐ[K] Ω) (hφ : ∀ a, φ a ∈ w ↔ a ∈ w) :
    ∀ k : ℕ, ∀ a, (φ ^ k) a ∈ w ↔ a ∈ w := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih => intro a; rw [pow_succ', AlgEquiv.mul_apply, hφ, ih]

theorem valuation_apply_eq_of_stabilizes_of_periodic (φ : Ω ≃ₐ[K] Ω) (hφ : ∀ a, φ a ∈ w ↔ a ∈ w) (b : Ω)
    (hper : ∃ N, 0 < N ∧ (φ ^ N) b = b) : w.valuation (φ b) = w.valuation b := by
  obtain ⟨N, hN, hb⟩ := hper
  have hs : ∀ k : ℕ, (φ ^ (k + 1)) b = φ ((φ ^ k) b) := fun k => by
    rw [pow_succ', AlgEquiv.mul_apply]
  rcases lt_trichotomy (w.valuation (φ b)) (w.valuation b) with h | h | h
  · exfalso
    have step : ∀ k : ℕ, w.valuation ((φ ^ (k + 1)) b) < w.valuation ((φ ^ k) b) := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih => rw [hs (k + 1), hs k]; exact (valuation_apply_lt_iff_of_stabilizes w φ hφ _ _).mpr (by rwa [← hs k])
    have chain : ∀ k : ℕ, w.valuation ((φ ^ (k + 1)) b) < w.valuation b := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih => exact (step (k + 1)).trans ih
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have := chain M
    rw [hb] at this
    exact lt_irrefl _ this
  · exact h
  · exfalso
    have step : ∀ k : ℕ, w.valuation ((φ ^ k) b) < w.valuation ((φ ^ (k + 1)) b) := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih => rw [hs (k + 1), hs k]; exact (valuation_apply_lt_iff_of_stabilizes w φ hφ _ _).mpr (by rwa [← hs k])
    have chain : ∀ k : ℕ, w.valuation b < w.valuation ((φ ^ (k + 1)) b) := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih => exact ih.trans (step (k + 1))
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have := chain M
    rw [hb] at this
    exact lt_irrefl _ this

theorem valuation_apply_sub_lt_one_of_stabilizes₂ (φ : Ω ≃ₐ[K] Ω) (hφ : ∀ a, φ a ∈ w ↔ a ∈ w)
    (hres : ∀ a ∈ w, ∃ c : K, w.valuation (a - algebraMap K Ω c) < 1) :
    ∀ a ∈ w, w.valuation (φ a - a) < 1 := by
  intro a ha
  obtain ⟨c, hc⟩ := hres a ha
  have h1 : w.valuation (φ (a - algebraMap K Ω c)) < 1 := by
    have := (valuation_apply_lt_iff_of_stabilizes w φ hφ (a - algebraMap K Ω c) 1).mpr (by simpa using hc)
    simpa using this
  have : φ a - a = φ (a - algebraMap K Ω c) - (a - algebraMap K Ω c) := by
    rw [map_sub, AlgEquiv.commutes]; ring
  rw [this]
  exact Valuation.map_sub_lt _ h1 hc

end

end G
end PadicSections
