import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EntireQuotient
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors

open Filter Complex Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.ParameterGodementJacquet

theorem cancel {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h0 : ∃ s, f s ≠ 0) (h : ∀ s, f s * g s = 0) : ∀ s, g s = 0 := by
  obtain ⟨s₀, hs₀⟩ := h0
  have hU : IsOpen {s | f s ≠ 0} := isOpen_ne_fun hf.continuous continuous_const
  have := identity_theorem_of_eqOn_open hg (differentiable_const (0 : ℂ)) hU (z₀ := s₀) hs₀ (fun s hs => (mul_eq_zero.1 (h s)).resolve_left hs)
  intro s; rw [this]

section
variable (𝕜 : Type) [RCLike 𝕜]
theorem EL_multiset_add (L L' : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft 𝕜 (L + L') s = GaussianGammaProductLeft 𝕜 L s * GaussianGammaProductLeft 𝕜 L' s := by simp [GaussianGammaProductLeft]
theorem ER_multiset_add (L L' : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight 𝕜 (L + L') s = GaussianGammaProductRight 𝕜 L s * GaussianGammaProductRight 𝕜 L' s := by simp [GaussianGammaProductRight]
theorem EL_nsmul_eq_pow (d : ℕ) (L : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft 𝕜 (d • L) s = GaussianGammaProductLeft 𝕜 L s ^ d := by
  induction d with
  | zero => simp [GaussianGammaProductLeft]
  | succ d ih => rw [succ_nsmul, EL_multiset_add, ih, pow_succ]
theorem ER_nsmul_eq_pow (d : ℕ) (L : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight 𝕜 (d • L) s = GaussianGammaProductRight 𝕜 L s ^ d := by
  induction d with
  | zero => simp [GaussianGammaProductRight]
  | succ d ih => rw [succ_nsmul, ER_multiset_add, ih, pow_succ]
theorem EL_sum_eq_prod₂ {ι : Type} (t : Finset ι) (L : ι → Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft 𝕜 (∑ i ∈ t, L i) s = ∏ i ∈ t, GaussianGammaProductLeft 𝕜 (L i) s := by
  induction t using Finset.induction_on with
  | empty => simp [GaussianGammaProductLeft]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, EL_multiset_add, ih]
theorem ER_sum_eq_prod₃ {ι : Type} (t : Finset ι) (L : ι → Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight 𝕜 (∑ i ∈ t, L i) s = ∏ i ∈ t, GaussianGammaProductRight 𝕜 (L i) s := by
  induction t using Finset.induction_on with
  | empty => simp [GaussianGammaProductRight]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ER_multiset_add, ih]
end

theorem ddR : dd ℝ = 1 := Module.finrank_self ℝ
theorem ddC : dd ℂ = 2 := Complex.finrank_real_complex

theorem invLeftGamma_real_zero (z : ℂ) : iL ℝ (0, z) = (Gammaℝ z)⁻¹ := by simp [iL, ddR, wt]
theorem invLeftGamma_real_one (z : ℂ) : iL ℝ (1, z) = (Gammaℝ (z + 1))⁻¹ := by simp [iL, ddR, wt]
theorem invLeftGamma_real_neg_one (z : ℂ) : iL ℝ (-1, z) = (Gammaℝ (z + 1))⁻¹ := by
  have : ((-1 : ℤ) % 2).toNat = 1 := by decide
  simp [iL, ddR, wt, this]
theorem invLeftGamma_complex_zero (z : ℂ) : iL ℂ (0, z) = (Gammaℂ z)⁻¹ := by simp [iL, ddC, wt]
theorem invRightGamma_real_zero (z : ℂ) : iR ℝ (0, z) = (Gammaℝ (1 - z))⁻¹ := by
  have : iR ℝ (0, z) = I ^ (-(wt ℝ 0 : ℤ)) * iL ℝ (-0, 1 - z) := rfl
  rw [this, neg_zero, invLeftGamma_real_zero]; simp [wt, ddR]
theorem invRightGamma_real_one (z : ℂ) : iR ℝ (1, z) = I⁻¹ * (Gammaℝ (1 - z + 1))⁻¹ := by
  have : iR ℝ (1, z) = I ^ (-(wt ℝ 1 : ℤ)) * iL ℝ (-1, 1 - z) := rfl
  rw [this, invLeftGamma_real_neg_one]; simp [wt, ddR]
theorem iR_complex_zero_eq_inv_Gamma (z : ℂ) : iR ℂ (0, z) = (Gammaℂ (1 - z))⁻¹ := by
  have : iR ℂ (0, z) = I ^ (-(wt ℂ 0 : ℤ)) * iL ℂ (-0, 1 - z) := rfl
  rw [this, neg_zero, invLeftGamma_complex_zero]; simp [wt, ddC]

theorem dup (s : ℂ) : GaussianGammaProductRight ℂ {(0, 0)} s * GaussianGammaProductLeft ℝ {(0, 0), (1, 0)} s = I * (GaussianGammaProductLeft ℂ {(0, 0)} s * GaussianGammaProductRight ℝ {(0, 0), (1, 0)} s) := by
  have e1 : GaussianGammaProductRight ℂ {(0, 0)} s = exp (s ^ 2) * (Gammaℂ (1 - s))⁻¹ := by simp [GaussianGammaProductRight, iR_complex_zero_eq_inv_Gamma]
  have e2 : GaussianGammaProductLeft ℂ {(0, 0)} s = exp (s ^ 2) * (Gammaℂ s)⁻¹ := by simp [GaussianGammaProductLeft, invLeftGamma_complex_zero]
  have e3 : GaussianGammaProductLeft ℝ {(0, 0), (1, 0)} s = exp (s ^ 2) * (Gammaℝ s)⁻¹ * (exp (s ^ 2) * (Gammaℝ (s + 1))⁻¹) := by simp [GaussianGammaProductLeft, invLeftGamma_real_zero, invLeftGamma_real_one]
  have e4 : GaussianGammaProductRight ℝ {(0, 0), (1, 0)} s = exp (s ^ 2) * (Gammaℝ (1 - s))⁻¹ * (exp (s ^ 2) * (I⁻¹ * (Gammaℝ (1 - s + 1))⁻¹)) := by simp [GaussianGammaProductRight, invRightGamma_real_zero, invRightGamma_real_one]
  rw [e1, e2, e3, e4, ← Gammaℝ_mul_Gammaℝ_add_one s, ← Gammaℝ_mul_Gammaℝ_add_one (1 - s), mul_inv, mul_inv]
  have : I * I⁻¹ = 1 := mul_inv_cancel₀ I_ne_zero
  linear_combination (-(exp (s ^ 2) * ((Gammaℝ s)⁻¹ * (Gammaℝ (s + 1))⁻¹) * (exp (s ^ 2) * (Gammaℝ (1 - s))⁻¹ * (exp (s ^ 2) * (Gammaℝ (1 - s + 1))⁻¹)))) * this

theorem exists_EL_complex_ne_zero : ∃ s, GaussianGammaProductLeft ℂ {(0, 0)} s ≠ 0 := by
  refine ⟨1, ?_⟩
  have e2 : GaussianGammaProductLeft ℂ {(0, 0)} 1 = exp (1 ^ 2) * (Gammaℂ 1)⁻¹ := by simp [GaussianGammaProductLeft, invLeftGamma_complex_zero]
  rw [e2]
  exact mul_ne_zero (exp_ne_zero _) (inv_ne_zero (by rw [Gammaℂ_one]; simp [Real.pi_ne_zero]))
end GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
