import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FiniteOrbit

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K]

theorem not_valuation_galois_apply_lt_of_stabilizes {u : ValuationSubring (HE.Cl K)} {σ : HE.GK K}
    (hσ : ∀ x, σ x ∈ u ↔ x ∈ u) (a : HE.Cl K) : ¬ u.valuation (σ a) < u.valuation a := by
  intro h
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hx : u.valuation (σ a / a) < 1 := by
    rw [map_div₀]; exact (div_lt_one₀ ((Valuation.pos_iff _).2 ha)).2 h
  have step : ∀ k : ℕ, u.valuation ((σ ^ (k + 1)) a) < u.valuation ((σ ^ k) a) := by
    intro k
    have hk0 : (σ ^ k) a ≠ 0 := by
      intro h0; apply ha; exact (map_eq_zero_iff _ (σ ^ k).injective).1 h0
    have e : (σ ^ (k + 1)) a = (σ ^ k) (σ a / a) * (σ ^ k) a := by
      rw [pow_succ, AlgEquiv.mul_apply, ← map_mul, div_mul_cancel₀ _ ha]
    rw [e, map_mul]
    have h1 : u.valuation ((σ ^ k) (σ a / a)) < 1 :=
      (valuation_apply_lt_one_iff_of_stabilizes₂ (pow_apply_mem_valuationSubring_iff hσ k) _).2 hx
    exact mul_lt_of_lt_one_left ((Valuation.pos_iff _).2 hk0) h1
  have dec : ∀ n : ℕ, 1 ≤ n → u.valuation ((σ ^ n) a) < u.valuation a := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simpa using step 0
      · exact lt_trans (step n) (ih h0)
  obtain ⟨N, hN, hNa⟩ := exists_galois_pow_apply_eq_self₂ σ a
  have h2 := dec N hN
  rw [hNa] at h2
  exact lt_irrefl _ h2

theorem valuation_galois_apply_eq_of_stabilizes {u : ValuationSubring (HE.Cl K)} {σ : HE.GK K}
    (hσ : ∀ x, σ x ∈ u ↔ x ∈ u) (a : HE.Cl K) : u.valuation (σ a) = u.valuation a := by
  rcases lt_trichotomy (u.valuation (σ a)) (u.valuation a) with h | h | h
  · exact absurd h (not_valuation_galois_apply_lt_of_stabilizes hσ a)
  · exact h
  · have h2 := not_valuation_galois_apply_lt_of_stabilizes (inv_apply_mem_valuationSubring_iff hσ) (σ a)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h2
    exact absurd h h2

end G
end PadicSections
