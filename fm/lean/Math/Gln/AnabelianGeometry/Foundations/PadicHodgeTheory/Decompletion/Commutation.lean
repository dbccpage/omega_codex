import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.Trace

noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

theorem exists_coeffs_of_mem_span_range (k : FinitePadicSubfield l) {n : Type} [Fintype n] (v : n → ℂ_[l]) (x : ℂ_[l])
    (hx : x ∈ Submodule.span k.1 (Set.range v)) : ∃ c : n → ℂ_[l], (∀ i, c i ∈ k.1) ∧ x = ∑ i, c i * v i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k.1).mp hx
  exact ⟨fun i => (c i : ℂ_[l]), fun i => (c i).2, Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl⟩

theorem fixed_of_mem_span_range (k : FinitePadicSubfield l) {n : Type} [Fintype n] (v : n → ℂ_[l]) (g : Au l)
    (hk : ∀ a ∈ k.1, g a = a) (hv : ∀ i, g (v i) = v i) (x : ℂ_[l])
    (hx : x ∈ Submodule.span k.1 (Set.range v)) : g x = x := by
  obtain ⟨c, hc, rfl⟩ := exists_coeffs_of_mem_span_range k v x hx
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hk _ (hc i), hv i]

theorem exists_norm_apply_sub_le_of_mem_span (k : FinitePadicSubfield l) {n : Type} [Fintype n] (v : n → ℂ_[l]) (x : ℂ_[l])
    (hx : x ∈ Submodule.span k.1 (Set.range v)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ : Au l) (δ : ℝ),
      (∀ a ∈ k.1, σ a = a) → (∀ i, ‖σ (v i) - v i‖ ≤ δ) → ‖σ x - x‖ ≤ B * δ := by
  obtain ⟨c, hc, rfl⟩ := exists_coeffs_of_mem_span_range k v x hx
  refine ⟨∑ i, ‖c i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun σ δ hk hv => ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul, hk _ (hc i), ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)

theorem apply_comm_of_fixed (k : FinitePadicSubfield l) (hn : ∀ σ : Au l, Iso σ → ∀ a ∈ k.1, σ a ∈ k.1)
    (τ γ : Au l) (hτ : Iso τ) (hγ : IsIsometryFixingField k γ) (x : ℂ_[l]) (hx : ∀ g, IsCyclotomicKernelElement k g → g x = x) :
    γ (τ x) = τ (γ x) := by
  set g := γ⁻¹ * τ⁻¹ * γ * τ with hg
  have hgiso : Iso g := T7_C_iso_mul (T7_C_iso_mul (T7_C_iso_mul
    (T7_C_iso_inv hγ.1) (T7_C_iso_inv hτ)) hγ.1) hτ
  have hgk : ∀ a ∈ k.1, g a = a := by
    intro a ha
    have h1 : τ a ∈ k.1 := hn τ hτ a ha
    have h2 : γ⁻¹ a = a := (Gk_inv_of_Gk hγ).2 a ha
    simp only [hg, T2a_mul_apply, hγ.2 _ h1]
    rw [show τ⁻¹ (τ a) = a from τ.symm_apply_apply a, h2]
  have hgchi : chi g = 1 := by
    simp only [hg, T2a_chi_mul]
    have e1 := T7_C_chi_inv γ
    have e2 := T7_C_chi_inv τ
    linear_combination (chi τ⁻¹ * chi τ) * e1 + e2
  have hgx : g x = x := hx g ⟨⟨hgiso, hgk⟩, hgchi⟩
  have e : γ * τ = τ * γ * g := by simp only [hg]; group
  calc γ (τ x) = (γ * τ) x := rfl
    _ = (τ * γ * g) x := by rw [e]
    _ = τ (γ x) := by simp only [T2a_mul_apply, hgx]

end PadicSections.G.SectionDatumSenTheory
