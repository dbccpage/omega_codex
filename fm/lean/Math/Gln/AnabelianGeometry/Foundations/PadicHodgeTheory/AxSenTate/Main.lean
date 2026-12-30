import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.AxLemma
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.CyclotomicKernel
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem axLemma_of_G0 (hG0 : G0) : AxLemma₄ := by
  intro l _
  refine ⟨(l : ℝ) ^ (4 : ℝ), ?_⟩
  intro K hK x Δ hΔ hH
  have hl1 := one_le_cast_prime (l := l)
  have hc1 : (1 : ℝ) ≤ (l : ℝ) ^ (4 : ℝ) := Real.one_le_rpow hl1 (by norm_num)
  obtain ⟨x₀, hx₀, hxx⟩ := T2a_dense (l := l) x hΔ
  have hint : IsIntegral K x₀ := (hx₀.tower_top K).isIntegral
  have hH0 : ∀ σ : Au l, Iso σ → (∀ a ∈ K, σ a = a) → ‖σ x₀ - x₀‖ ≤ Δ := by
    intro σ hσ hK'
    have e : σ x₀ - x₀ = σ (x₀ - x) + ((σ x - x) + (x - x₀)) := by rw [map_sub]; ring
    rw [e]
    have h1 : ‖σ (x₀ - x)‖ ≤ Δ := by rw [hσ, ← norm_neg, neg_sub]; exact hxx.le
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hH σ hσ hK') hxx.le)
  obtain ⟨w, hw, hxw⟩ := ax_lemma_degree_bound hG0 K hK _ x₀ hint rfl Δ hΔ hH0
  refine ⟨w, hw, ?_⟩
  have hCw : AxDegreeConstant l (minpoly K x₀).natDegree * Δ ≤ (l : ℝ) ^ (4 : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right (axDegreeConstant_le_pow_four _) hΔ.le
  rw [show x - w = (x - x₀) + (x₀ - w) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hxx.le.trans (le_mul_of_one_le_left hΔ.le hc1)) (hxw.trans hCw))

end PadicSections.G.SectionDatumSenTheory
