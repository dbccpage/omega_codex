import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.Statements

noncomputable section

open Classical

namespace PadicSections.G.PrimePowerNormBound

open Matrix

theorem norm_prime_pow_padic (l : ℕ) [Fact l.Prime] (s : ℕ) : ‖(l : ℚ_[l]) ^ s‖ = ((l : ℝ)⁻¹) ^ s := by
  rw [norm_pow, Padic.norm_p]

theorem padicNorm_prime_pow_le_one (l : ℕ) [Fact l.Prime] (s : ℕ) : ‖(l : ℚ_[l]) ^ s‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le

theorem big (l : ℕ) [Fact l.Prime] (x : ℚ_[l]) (s : ℕ) (hs : ‖x‖ ≤ (l : ℝ) ^ s) :
    ‖(l : ℚ_[l]) ^ s * x‖ ≤ 1 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rw [norm_mul, norm_prime_pow_padic, inv_pow]
  rw [inv_mul_le_iff₀ (pow_pos hl s)]; simpa using hs

theorem nonzeroMatrixIntegralRow_holds : PadicSections.G.MatrixVanishingStatements.NonzeroMatrixIntegralRow := by
  intro l _ n _ μ w hμ ⟨jw, hjw⟩
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, μ i j ≠ 0 := by
    by_contra hc; push Not at hc; exact hμ (Matrix.ext hc)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨s₁, hs₁⟩ := pow_unbounded_of_one_lt (∑ j, ‖μ i₀ j‖) hl1
  set s := s₁ + jw with hsdef
  have hle : ∀ j, ‖(l : ℚ_[l]) ^ s * μ i₀ j‖ ≤ 1 := by
    intro j
    apply big
    have h1 : ‖μ i₀ j‖ ≤ ∑ j, ‖μ i₀ j‖ :=
      Finset.single_le_sum (f := fun j => ‖μ i₀ j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : (l : ℝ) ^ s₁ ≤ (l : ℝ) ^ s := pow_le_pow_right₀ hl1.le (by omega)
    linarith
  refine ⟨fun j => ⟨(l : ℚ_[l]) ^ s * μ i₀ j, hle j⟩, ?_, ?_⟩
  · intro h0
    have e := congrArg (fun t : n → ℤ_[l] => ((t j₀ : ℤ_[l]) : ℚ_[l])) h0
    simp only [Pi.zero_apply, PadicInt.coe_zero] at e
    have e' : (l : ℚ_[l]) ^ s * μ i₀ j₀ = 0 := e
    rcases mul_eq_zero.mp e' with h | h
    · exact (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) h
    · exact hij h
  · intro v hv
    have hdot : ((fun j => (((⟨(l : ℚ_[l]) ^ s * μ i₀ j, hle j⟩ : ℤ_[l])) : ℚ_[l])) ⬝ᵥ v) =
        (l : ℚ_[l]) ^ s * (μ *ᵥ v) i₀ := by
      simp only [dotProduct, Matrix.mulVec]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      show (l : ℚ_[l]) ^ s * μ i₀ j * v j = _
      ring
    have hsplit : (l : ℚ_[l]) ^ s * (μ *ᵥ v) i₀ =
        (l : ℚ_[l]) ^ s * (μ *ᵥ v - w) i₀ + (l : ℚ_[l]) ^ s₁ * ((l : ℚ_[l]) ^ jw * w i₀) := by
      simp only [Pi.sub_apply, hsdef, pow_add]; ring
    rw [hdot, hsplit]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_one₀ (padicNorm_prime_pow_le_one l s) (norm_nonneg _) (hv i₀)
    · rw [norm_mul]
      exact mul_le_one₀ (padicNorm_prime_pow_le_one l s₁) (norm_nonneg _) (hjw i₀)

end PadicSections.G.PrimePowerNormBound
