import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound

theorem tsum_exp_diffOn {ι J : Type} [Fintype J] {m : ℕ} (c : ι → J → ℂ) (lam : ι → J → Fin m → ℂ)
    (U : Set (Fin m → ℂ)) (hU : IsOpen U) (hUc : IsPreconnected U) (u₀ : Fin m → ℂ) (hu₀ : u₀ ∈ U)
    (w : ι → ℝ) (hw : Summable w)
    (hb : ∀ p, ∀ u ∈ U, ∀ j, ‖c p j‖ * Real.exp ((∑ a, lam p j a * u a).re) * (1 + ∑ a, ‖lam p j a‖) ≤ w p) :
    DifferentiableOn ℂ (fun u => ∑' p, ∑ j, c p j * exp (∑ a, lam p j a * u a)) U := by
  classical
  let L : ι → J → (Fin m → ℂ) →L[ℂ] ℂ := fun p j => ∑ a, lam p j a • ContinuousLinearMap.proj a
  have hL : ∀ p j (v : Fin m → ℂ), L p j v = ∑ a, lam p j a * v a := by
    intro p j v; simp [L]
  have hLn : ∀ p j, ‖L p j‖ ≤ ∑ a, ‖lam p j a‖ := by
    intro p j
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
    rw [hL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (norm_nonneg _)
  have hF : ∀ p u, u ∈ U → HasFDerivAt (fun v => ∑ j, c p j * exp (∑ a, lam p j a * v a))
      (∑ j, (c p j * exp (∑ a, lam p j a * u a)) • L p j) u := by
    intro p u _
    apply HasFDerivAt.fun_sum
    intro j _
    have h1 : HasFDerivAt (fun v : Fin m → ℂ => ∑ a, lam p j a * v a) (L p j) u := by
      have := (L p j).hasFDerivAt (x := u)
      convert this using 1
      funext v; exact (hL p j v).symm
    have h2 := h1.cexp.const_mul (c p j)
    rw [mul_smul]
    exact h2
  have hterm : ∀ p, ∀ u ∈ U, ∀ j, ‖c p j * exp (∑ a, lam p j a * u a)‖ * (1 + ‖L p j‖) ≤ w p := by
    intro p u hu j
    refine le_trans ?_ (hb p u hu j)
    rw [norm_mul, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (by linarith [hLn p j]) (by positivity)
  have hw' : Summable fun p => (Fintype.card J : ℝ) * w p := hw.mul_left _
  have hbd : ∀ p u, u ∈ U → ‖∑ j, (c p j * exp (∑ a, lam p j a * u a)) • L p j‖ ≤ (Fintype.card J : ℝ) * w p := by
    intro p u hu
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ : J => w p) fun j _ => ?_) (by simp [Finset.sum_const, nsmul_eq_mul])
    rw [norm_smul]
    refine le_trans ?_ (hterm p u hu j)
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (L p j)]) (norm_nonneg _)
  have h0 : Summable fun p => ∑ j, c p j * exp (∑ a, lam p j a * u₀ a) := by
    refine Summable.of_norm_bounded hw' fun p => ?_
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ : J => w p) fun j _ => ?_) (by simp [Finset.sum_const, nsmul_eq_mul])
    refine le_trans ?_ (hterm p u₀ hu₀ j)
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg (L p j)])
  intro u hu
  exact (hasFDerivAt_tsum_of_isPreconnected hw' hU hUc hF hbd hu₀ h0 hu).differentiableAt.differentiableWithinAt
end ArtinGaloisProofs.ResidueExpansionBound
