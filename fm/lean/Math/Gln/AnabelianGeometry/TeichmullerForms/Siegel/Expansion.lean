import Gln.AnabelianGeometry.TeichmullerForms.Siegel.DifferentialEstimate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem IsThetaFamily.expansion {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R] [Countable R]
    {ψ : ℚ_[p] → R} {θ : (n ⊕ n → ℚ_[p]) → R} (h : IsThetaFamily ψ θ) (h1 : 1 ∈ Set.range θ)
    (bound : R → ℝ) (y : n ⊕ n → ℚ_[p]) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ v : MulRingSeminorm R, IsNonarchimedean v → v p = (p : ℝ)⁻¹ →
      (∀ f, v f ≤ bound f) → ∀ D : Derivation ℚ R R,
        ∃ w, ‖w‖ ≤ p ^ k ∧ p ^ (2 * k) * v (D (θ y)) ≤ C * v (D (θ w)) := by
  obtain ⟨z, hz⟩ := h1
  obtain ⟨c, hc⟩ := h.exists_isDifferentialBounded hz bound y
  refine ⟨p ^ (2 * c) * c + 1, (eventually_ge_atTop c).mono fun k hk v hv hvp hB D => ?_⟩
  obtain ⟨k, rfl⟩ := exists_add_of_le hk
  by_contra! small
  have hC : (0 : ℝ) < p ^ (2 * c) * c + 1 := by positivity
  simp only [← lt_div_iff₀' hC] at small
  generalize hM : p ^ (2 * (c + k)) * v (D (θ y)) / (p ^ (2 * c) * c + 1) = M at small
  have pos : 0 < M := (apply_nonneg _ _).trans_lt (small 0 (by simp))
  have key : p ^ (2 * k) * v (D (θ y)) ≤ c * M := by
    simpa [hz] using hc v hv hvp hB D k M pos.le fun w hw => (small w hw).le
  rw [div_eq_iff hC.ne', mul_add, pow_add] at hM
  linarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ p ^ (2 * c))]

end MainClauses.AnabelianReciprocity.Forms.Siegel
