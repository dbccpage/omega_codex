import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.NewtonBoundAttained
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.GaussNormAttained
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {r : ℕ}

theorem exists_coeff_valuation_max (b : ConstantFieldWithResidueMap l Ω κ) (p : MvPolynomial (Fin r) Ω) :
    ∃ μ, ∀ μ', EmbeddingNormValuation b (p.coeff μ') ≤ EmbeddingNormValuation b (p.coeff μ) := by
  by_cases hp : p = 0
  · exact ⟨0, fun μ' => by simp [hp]⟩
  have hne : p.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨μ₀, -, hmax⟩ := p.support.exists_max_image (fun μ => EmbeddingNormValuation b (p.coeff μ)) hne
  refine ⟨μ₀, fun μ => ?_⟩
  by_cases hμ : μ ∈ p.support
  · exact hmax μ hμ
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hμ, map_zero]; exact zero_le

end

theorem gaussMaximum_holds : MaxRootNormAttained := by
  intro l _ Ω κ _ _ b r ch hmon hdeg
  have : IsAlgClosed Ω := b.ok.1.1
  set w := EmbeddingNormValuation b with hw
  set N := ch.natDegree with hN
  choose μ hμ using fun k => exists_coeff_valuation_max b (ch.coeff k)
  have hroot : ∀ k < N, ∃ d : Ω, d ^ (N - k) = (ch.coeff k).coeff (μ k) := fun k hk =>
    IsAlgClosed.exists_pow_nat_eq _ (by omega)
  choose! d hd using hroot
  obtain ⟨k₀, hk₀, hmax⟩ := (Finset.range N).exists_max_image (fun k => w (d k))
    ⟨0, Finset.mem_range.2 hdeg⟩
  have hk₀' : k₀ < N := Finset.mem_range.1 hk₀
  set γ := w (d k₀)
  have hGk : ∀ k < N, w ((ch.coeff k).coeff (μ k)) ≤ γ ^ (N - k) := fun k hk => by
    rw [← hd k hk, map_pow]
    exact pow_le_pow_left' (hmax k (Finset.mem_range.2 hk)) _
  have hG0 : w ((ch.coeff k₀).coeff (μ k₀)) = γ ^ (N - k₀) := by rw [← hd k₀ hk₀', map_pow]
  obtain ⟨c, hc1, hc2⟩ := exists_eval_attains_gaussNorm b (ch.coeff k₀)
  have hbound : ∀ c' : Fin r → Ω, (∀ j, w (c' j) ≤ 1) → ∀ k < (ch.map (MvPolynomial.eval c')).natDegree,
      w ((ch.map (MvPolynomial.eval c')).coeff k) ≤ γ ^ ((ch.map (MvPolynomial.eval c')).natDegree - k) := by
    intro c' hc' k hk
    rw [hmon.natDegree_map] at hk ⊢
    rw [Polynomial.coeff_map]
    exact valuation_eval_le_gaussNorm b _ _ (fun μ' => (hμ k μ').trans (hGk k hk)) c' hc'
  have hmc : (ch.map (MvPolynomial.eval c)).Monic := hmon.map _
  have hdm : (ch.map (MvPolynomial.eval c)).natDegree = N := hmon.natDegree_map _
  have heq : w ((ch.map (MvPolynomial.eval c)).coeff k₀) = γ ^ ((ch.map (MvPolynomial.eval c)).natDegree - k₀) := by
    rw [hdm, Polynomial.coeff_map]
    refine le_antisymm ?_ ?_
    · exact valuation_eval_le_gaussNorm b _ _ (fun μ' => (hμ k₀ μ').trans (hGk k₀ hk₀')) c hc1
    · rw [← hG0]; exact hc2 _
  obtain ⟨ξ, hξ, hwξ⟩ := exists_root_valuation_eq_newton_bound w _ hmc γ (hbound c hc1) k₀ (by rw [hdm]; exact hk₀') heq
  have hn : ∀ z : Ω, ‖b.j z‖ = (w z : ℝ) := fun z => (coe_embeddingNormValuation b z).symm
  have h1 : ∀ z : Ω, w z ≤ 1 ↔ ‖b.j z‖ ≤ 1 := fun z => by rw [hn, ← NNReal.coe_one, NNReal.coe_le_coe]
  refine ⟨c, ξ, fun j => (h1 _).1 (hc1 j), hξ, ?_, ?_, ⟨k₀, hk₀', μ k₀, ?_⟩⟩
  · intro c' ξ' hc' hξ'
    rw [hn, hn, NNReal.coe_le_coe, hwξ]
    exact valuation_root_le_newton_bound w _ (hmon.map _) γ (hbound c' fun j => (h1 _).2 (hc' j)) ξ' hξ'
  · intro k hk μ'
    rw [hn, hn, ← NNReal.coe_pow, NNReal.coe_le_coe, hwξ]
    exact (hμ k μ').trans (hGk k hk)
  · rw [hn, hn, ← NNReal.coe_pow, hwξ, hG0]

end PadicSections.G.LocalCurveModels
