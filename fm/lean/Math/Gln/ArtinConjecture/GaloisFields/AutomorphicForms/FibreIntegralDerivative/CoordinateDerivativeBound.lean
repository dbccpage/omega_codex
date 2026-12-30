import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.ComponentDerivativeBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.IntegrandComponents
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem abs_ent (y : Fin N → Fin N → ℝ) (a b : Fin N) : |y a b| ≤ ‖y‖ := by
  have := (norm_le_pi_norm (y a) b).trans (norm_le_pi_norm y a)
  rwa [Real.norm_eq_abs] at this

theorem norm_hm_apply_le_two_mul_norm (y : Fin N → Fin N → ℝ) (a b : Fin N) : ‖hm y a b‖ ≤ 2 * ‖y‖ := by
  rw [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_apply]
  have h1 := abs_ent y a b
  have h2 := abs_ent y b a
  calc ‖(((y a b + y b a) / 2 : ℝ) : ℂ) + I * (((y a b - y b a) / 2 : ℝ) : ℂ)‖
      ≤ ‖(((y a b + y b a) / 2 : ℝ) : ℂ)‖ + ‖I * (((y a b - y b a) / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |(y a b + y b a) / 2| + |(y a b - y b a) / 2| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ 2 * ‖y‖ := by
        rw [abs_div, abs_div, abs_two]
        have := abs_add_le (y a b) (y b a)
        have := abs_sub (y a b) (y b a)
        linarith

theorem M_bd (P A : Matrix (Fin N) (Fin N) ℂ) (B : ℝ) (hA : ∀ l l', ‖A l l'‖ ≤ B) (k b' : Fin N) :
    ‖(P * A * P) k b'‖ ≤ B * ∑ l, ∑ l', ‖P k l‖ * ‖P l' b'‖ := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l' _ => ?_
  rw [norm_mul, norm_mul]
  have := hA l l'
  have h0 : 0 ≤ ‖P k l‖ := norm_nonneg _
  have h1 : 0 ≤ ‖P l' b'‖ := norm_nonneg _
  nlinarith [mul_nonneg h0 h1]

theorem exists_hasFDerivAt_du_snd_bound (x : X.H) : ∃ C4 : ℝ, 0 ≤ C4 ∧ ∀ (w : X.H × X.H) (σ : X.Φ) (a b' : Fin N) (x' : X.H),
    ∃ L : X.H →L[ℝ] ℂ, HasFDerivAt (fun y' => X.du x y' 1 w σ a b') L x' ∧ ∀ h, ‖L h‖ ≤ C4 * ‖w‖ * ‖h‖ := by
  set S : X.Φ → Fin N → ℝ := fun σ b' => ∑ k, ∑ l, ∑ l', ‖(hm (x σ))⁻¹ k l‖ * ‖(hm (x σ))⁻¹ l' b'‖ with hS
  have hS0 : ∀ σ b', 0 ≤ S σ b' := fun σ b' => by simp only [hS]; positivity
  refine ⟨4 * ∑ σ, ∑ b', S σ b', by positivity, fun w σ a b' x' => ?_⟩
  set P := (hm (x σ))⁻¹ with hP
  set M := P * hm (w.1 σ) * P with hM
  let ℓ : Fin N → X.H →L[ℝ] ℂ := fun k =>
    (LinearMap.toContinuousLinearMap (ArtinGaloisProofs.FiberIntegralSmoothness.hmE (N := N) a k)).comp (ContinuousLinearMap.proj σ)
  have hℓ : ∀ k y, ℓ k y = hm (y σ) a k := fun k y => rfl
  have hf : (fun y' => X.du x y' 1 w σ a b') = fun y' => (hm (w.2 σ) * P) a b' - ∑ k, ℓ k y' * M k b' := by
    funext y'
    rw [du_one_eq]
    simp only [Matrix.sub_apply, Matrix.mul_apply, hℓ, hM, hP]
  refine ⟨0 - ∑ k, M k b' • ℓ k, ?_, fun h => ?_⟩
  · rw [hf]
    have h2 := (hasFDerivAt_const ((hm (w.2 σ) * P) a b') x').sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (ℓ k).hasFDerivAt.mul_const (M k b'))
    exact h2
  · have e : (0 - ∑ k, M k b' • ℓ k) h = -∑ k, M k b' * hm (h σ) a k := by simp [hℓ]
    rw [e, norm_neg]
    have hw : ∀ l l', ‖hm (w.1 σ) l l'‖ ≤ 2 * ‖w‖ := fun l l' =>
      (norm_hm_apply_le_two_mul_norm _ l l').trans (by
        have := (norm_le_pi_norm w.1 σ).trans (norm_fst_le w); linarith)
    have hh : ∀ k, ‖hm (h σ) a k‖ ≤ 2 * ‖h‖ := fun k =>
      (norm_hm_apply_le_two_mul_norm _ a k).trans (by have := norm_le_pi_norm h σ; linarith)
    calc ‖∑ k, M k b' * hm (h σ) a k‖ ≤ ∑ k, ‖M k b'‖ * ‖hm (h σ) a k‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_); simp [norm_mul]
      _ ≤ ∑ k, (2 * ‖w‖ * ∑ l, ∑ l', ‖P k l‖ * ‖P l' b'‖) * (2 * ‖h‖) :=
          Finset.sum_le_sum fun k _ => mul_le_mul (M_bd P _ _ hw k b') (hh k) (norm_nonneg _) (by positivity)
      _ = 4 * S σ b' * ‖w‖ * ‖h‖ := by
          simp only [hS, ← hP, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun l' _ => by ring
      _ ≤ (4 * ∑ σ, ∑ b', S σ b') * ‖w‖ * ‖h‖ := by
          gcongr
          calc S σ b' ≤ ∑ b'', S σ b'' := Finset.single_le_sum (fun b'' _ => hS0 σ b'') (Finset.mem_univ b')
            _ ≤ ∑ σ', ∑ b'', S σ' b'' := Finset.single_le_sum (f := fun σ' => ∑ b'', S σ' b'')
                (fun σ' _ => Finset.sum_nonneg fun b'' _ => hS0 σ' b'') (Finset.mem_univ σ)

end ArtinGaloisProofs.FiberIntegralDerivative
