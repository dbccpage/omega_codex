import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.LeibnizIdentity
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem sign_norm {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : ℂ) : ‖((Equiv.Perm.sign σ : ℤˣ) : ℤ) • z‖ = ‖z‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem prod_le_pow {n : ℕ} (f : Fin n → ℝ) (Wm : ℝ) (h0 : ∀ k, 0 ≤ f k) (h : ∀ k, f k ≤ Wm) :
    ∏ k, f k ≤ Wm ^ n := by
  calc ∏ k, f k ≤ ∏ _k : Fin n, Wm := Finset.prod_le_prod₀ (fun k _ => h0 k) fun k _ => h k
    _ = Wm ^ n := by simp

theorem norm_asum_le_factorial_mul {n : ℕ} (T : (Fin n → X.H × X.H) → ℂ) (W : Fin n → X.H × X.H) (B : ℝ)
    (hT : ∀ σ : Equiv.Perm (Fin n), ‖T (W ∘ σ)‖ ≤ B) : ‖signedPermutationSum T W‖ ≤ n ! * B := by
  unfold signedPermutationSum
  calc ‖∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • T (W ∘ σ)‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤˣ) : ℤ) • T (W ∘ σ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B := Finset.sum_le_sum fun σ _ => (sign_norm σ _).le.trans (hT σ)
    _ = n ! * B := by simp [Fintype.card_perm]

theorem norm_pr_mul_le {i j : ℕ} (α : (X.H × X.H) [⋀^Fin i]→L[ℝ] ℂ) (β : (X.H × X.H) [⋀^Fin j]→L[ℝ] ℂ)
    (A B Wm : ℝ) (hA : ∀ q, ‖α q‖ ≤ A * ∏ k, ‖q k‖) (hB : ∀ q, ‖β q‖ ≤ B * ∏ k, ‖q k‖) (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hWm : 0 ≤ Wm) (W : Fin (i + j) → X.H × X.H) (hW : ∀ k, ‖W k‖ ≤ Wm) :
    ‖pr (ContinuousLinearMap.mul ℝ ℂ) α β W‖ ≤ A * Wm ^ i * (B * Wm ^ j) := by
  simp only [pr, ContinuousLinearMap.mul_apply', norm_mul]
  refine mul_le_mul ((hA _).trans (mul_le_mul_of_nonneg_left
      (prod_le_pow _ _ (fun k => norm_nonneg _) fun k => hW _) hA0))
    ((hB _).trans (mul_le_mul_of_nonneg_left (prod_le_pow _ _ (fun k => norm_nonneg _) fun k => hW _) hB0))
    (norm_nonneg _) ?_
  positivity

theorem kf_bd (s : ℂ) (b c : X.δ) (z : X.H × X.H) (q : Fin (Fintype.card X.ι) → X.H × X.H) :
    ‖kf X s b c z q‖ ≤ (‖Psi X s b c (U X z)‖ * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
      ‖fderiv ℝ (U X) z‖ ^ Fintype.card X.ι) * ∏ r, ‖q r‖ := by
  rw [kf_apply, norm_mul]
  have h1 := (detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ).le_opNorm (fun r => fderiv ℝ (U X) z (q r))
  have h2 : ∏ r, ‖fderiv ℝ (U X) z (q r)‖ ≤ ‖fderiv ℝ (U X) z‖ ^ Fintype.card X.ι * ∏ r, ‖q r‖ := by
    calc ∏ r, ‖fderiv ℝ (U X) z (q r)‖ ≤ ∏ r, (‖fderiv ℝ (U X) z‖ * ‖q r‖) :=
          Finset.prod_le_prod₀ (fun r _ => norm_nonneg _) fun r _ => (fderiv ℝ (U X) z).le_opNorm _
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  calc ‖Psi X s b c (U X z)‖ * ‖detContinuousAlternating fun r => fderiv ℝ (U X) z (q r)‖
      ≤ ‖Psi X s b c (U X z)‖ * (‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
          (‖fderiv ℝ (U X) z‖ ^ Fintype.card X.ι * ∏ r, ‖q r‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem norm_fderiv_coordinateMap_le {x x' : X.H} (hx : x ∈ X.cone) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w σ i j, ‖X.du x x' 1 w σ i j‖ ≤ B * ‖w‖) : ‖fderiv ℝ (U X) (x, x')‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun w => ?_
  rw [U_fderiv X (z := (x, x')) hx]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => h w j.1 j.2.1 j.2.2

theorem norm_gf_le_norm_mul_prod {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (c : X.δ) (z : X.H × X.H) (q : Fin n → X.H × X.H) :
    ‖gf X Ω a c z q‖ ≤ ‖Ω a z‖ * ∏ k, ‖q k‖ := by
  rw [formComponent_apply]; exact (norm_le_pi_norm (Ω a z q) c).trans ((Ω a z).le_opNorm q)

omit X in
theorem ext_bd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (om : E → E [⋀^Fin n]→L[ℝ] F) {z : E}
    (hd : DifferentiableAt ℝ om z) {B : ℝ} (hB : ∀ h, ‖fderiv ℝ om z h‖ ≤ B * ‖h‖) (q : Fin (n + 1) → E) :
    ‖extDeriv om z q‖ ≤ ((n + 1) * B) * ∏ k, ‖q k‖ := by
  rw [extDeriv_apply hd]
  calc ‖∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (fun x => om x (Fin.removeNth i q)) z (q i)‖
      ≤ ∑ i : Fin (n + 1), ‖(-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (fun x => om x (Fin.removeNth i q)) z (q i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin (n + 1), B * ∏ k, ‖q k‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hs : ‖(-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (fun x => om x (Fin.removeNth i q)) z (q i)‖ =
            ‖fderiv ℝ (fun x => om x (Fin.removeNth i q)) z (q i)‖ := by
          rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> simp [h]
        rw [hs, fderiv_continuousAlternatingMap_apply_const_apply hd]
        calc ‖fderiv ℝ om z (q i) (Fin.removeNth i q)‖
            ≤ ‖fderiv ℝ om z (q i)‖ * ∏ k, ‖Fin.removeNth i q k‖ := (fderiv ℝ om z (q i)).le_opNorm _
          _ ≤ B * ‖q i‖ * ∏ k, ‖Fin.removeNth i q k‖ :=
              mul_le_mul_of_nonneg_right (hB _) (Finset.prod_nonneg fun k _ => norm_nonneg _)
          _ = B * ∏ k, ‖q k‖ := by
              rw [Fin.prod_univ_succAbove (fun k => ‖q k‖) i, mul_assoc]; rfl
    _ = _ := by simp; ring

theorem fd_bd {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) {z : X.H × X.H} (hd : DifferentiableAt ℝ (Ω a) z) (h : X.H × X.H) :
    ‖fderiv ℝ (Ω a) z h‖ ≤ ‖iteratedFDeriv ℝ 1 (Ω a) z‖ * ‖h‖ := by
  have h1 := (iteratedFDeriv ℝ 1 (Ω a) z).le_opNorm (fun _ => h)
  rw [iteratedFDeriv_one_apply] at h1
  simpa using h1

theorem norm_fderiv_formComponent_le {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (c : X.δ) {z : X.H × X.H} (hd : DifferentiableAt ℝ (Ω a) z)
    (hg : DifferentiableAt ℝ (gf X Ω a c) z) (h : X.H × X.H) (q : Fin n → X.H × X.H) :
    ‖fderiv ℝ (gf X Ω a c) z h q‖ ≤ (‖iteratedFDeriv ℝ 1 (Ω a) z‖ * ‖h‖) * ∏ k, ‖q k‖ := by
  rw [← fderiv_continuousAlternatingMap_apply_const_apply hg]
  simp only [formComponent_apply]
  have hdq : DifferentiableAt ℝ (fun z => Ω a z q) z :=
    (hd.hasFDerivAt.continuousAlternatingMap_apply_const q).differentiableAt
  rw [fderiv_comp_apply X hdq c h, fderiv_continuousAlternatingMap_apply_const_apply hd]
  exact (norm_le_pi_norm _ c).trans (((fderiv ℝ (Ω a) z h).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right (fd_bd X Ω a hd h) (Finset.prod_nonneg fun k _ => norm_nonneg _)))

end ArtinGaloisProofs.FiberIntegralDerivative
