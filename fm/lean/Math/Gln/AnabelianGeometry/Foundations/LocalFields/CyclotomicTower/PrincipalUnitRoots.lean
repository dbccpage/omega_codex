import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_J_root {l : ℕ} [Fact l.Prime] {D : ℕ} (hD : 0 < D) :
    ∃ N : ℕ, ∀ c : ℤ_[l], ‖c - 1‖ ≤ ((l : ℝ) ^ N)⁻¹ → ∃ w : ℤ_[l], w ^ D = c := by
  have hl := (Fact.out : l.Prime)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.one_lt
  have hD0 : ‖(D : ℤ_[l])‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact_mod_cast hD.ne'
  have hr : 0 < ‖(D : ℤ_[l])‖ ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ hl1)
  refine ⟨N, fun c hc => ?_⟩
  have h1 : ‖aeval (1 : ℤ_[l]) (X ^ D - C c)‖ < ‖aeval (1 : ℤ_[l]) (derivative (X ^ D - C c))‖ ^ 2 := by
    have e1 : aeval (1 : ℤ_[l]) (X ^ D - C c) = 1 - c := by simp
    have e2 : aeval (1 : ℤ_[l]) (derivative (X ^ D - C c)) = (D : ℤ_[l]) := by simp [derivative_X_pow]
    rw [e1, e2, norm_sub_rev]
    calc ‖c - 1‖ ≤ ((l : ℝ) ^ N)⁻¹ := hc
      _ = ((l : ℝ)⁻¹) ^ N := (inv_pow _ _).symm
      _ < _ := hN
  obtain ⟨w, hw, -⟩ := hensels_lemma h1
  refine ⟨w, ?_⟩
  have : aeval w (X ^ D - C c) = w ^ D - c := by simp
  rw [this, sub_eq_zero] at hw
  exact hw

end PadicSections.G.SectionDatumSenTheory
