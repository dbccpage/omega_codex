import Mathlib

noncomputable section

namespace PadicSections.G.TateHomSpan

open Matrix

theorem matrix_eq_zero_of_norm_mulVec_le_one₂ {l : ℕ} [Fact l.Prime] {m N : Type} [Fintype N] (c : Matrix m N ℚ_[l])
    (hc : ∀ x i, ‖(c *ᵥ x) i‖ ≤ 1) : c = 0 := by
  have hv : ∀ x i, (c *ᵥ x) i = 0 := by
    intro x i
    by_contra hne
    have hpos : 0 < ‖(c *ᵥ x) i‖ := norm_pos_iff.mpr hne
    have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    have hnl : ‖((l : ℚ_[l]))⁻¹‖ = l := by
      rw [norm_inv, Padic.norm_p]; simp
    obtain ⟨m0, hm0⟩ := pow_unbounded_of_one_lt (‖(c *ᵥ x) i‖⁻¹) hl
    have h1 := hc ((((l : ℚ_[l]))⁻¹) ^ m0 • x) i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, hnl] at h1
    have : (l : ℝ) ^ m0 ≤ ‖(c *ᵥ x) i‖⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hpos]
      calc ‖(c *ᵥ x) i‖ = ((l : ℝ) ^ m0)⁻¹ * ((l : ℝ) ^ m0 * ‖(c *ᵥ x) i‖) := by
            field_simp
        _ ≤ ((l : ℝ) ^ m0)⁻¹ * 1 := by gcongr
        _ = ((l : ℝ) ^ m0)⁻¹ := mul_one _
    linarith
  classical
  ext i j
  have := hv (Pi.single j 1) i
  simpa [Matrix.mulVec_single] using this

theorem span_coe_span_rat {F : Type} [Field F] [Algebra ℚ F] {V : Type} [AddCommGroup V] [Module F V]
    [Module ℚ V] [IsScalarTower ℚ F V] (S : Set V) :
    Submodule.span F ((Submodule.span ℚ S : Submodule ℚ V) : Set V) = Submodule.span F S := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have h : Submodule.span ℚ S ≤ (Submodule.span F S).restrictScalars ℚ := by
      rw [Submodule.span_le]; exact Submodule.subset_span
    exact h hx
  · exact Submodule.span_mono Submodule.subset_span

end PadicSections.G.TateHomSpan
