import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.IntegrationByPartsStep

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology Nat ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LieIntegrationByParts
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def W (σ : Fin n → Fin n) (l : List (Fin n)) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := l.foldr (fun b h => pd (σ b) b h) f

theorem W_cons (σ : Fin n → Fin n) (a : Fin n) (l : List (Fin n)) (f : GL (Fin n) 𝕜 → ℂ) : W σ (a :: l) f = pd (σ a) a (W σ l f) := rfl

theorem smooth_derivativeWord (hp : PartialDerivativeRulesOnGroup) (σ : Fin n → Fin n) (l : List (Fin n)) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) : Sm (W σ l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih => rw [W_cons]; exact (hp 𝕜 n _ ih).1 _ _

theorem W_comm (hp : PartialDerivativeRulesOnGroup) (σ : Fin n → Fin n) (l : List (Fin n)) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (k b : Fin n) :
    W σ l (pd k b f) = pd k b (W σ l f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [W_cons, W_cons, ih]; exact (hp 𝕜 n _ (smooth_derivativeWord hp σ l hf)).2.1 _ _ _ _

theorem exists_testFunction_derivativeWord_eq (σ : Fin n → Fin n) (l : List (Fin n)) {κ : Mx n 𝕜 → ℂ} (hκ : IsSmoothCompactSupportKernel κ) :
    ∃ κ' : Mx n 𝕜 → ℂ, IsSmoothCompactSupportKernel κ' ∧ W σ l (fun y : GL (Fin n) 𝕜 => κ y.val) = fun y => κ' y.val := by
  induction l with
  | nil => exact ⟨κ, hκ, rfl⟩
  | cons a l ih =>
    obtain ⟨κ', h1, h2⟩ := ih
    exact ⟨_, tfP h1 (σ a) a, by rw [W_cons, h2, pd_comp_val]⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem iter (hp : PartialDerivativeRulesOnGroup) (σ : Fin n → Fin n) (l : List (Fin n)) {κ : Mx n 𝕜 → ℂ} (hκ : IsSmoothCompactSupportKernel κ) : ∀ {F : GL (Fin n) 𝕜 → ℂ}, Sm F →
    ∫ X, ex0 (fun g => W σ l (fun y => κ y.val) g * F g) X ∂muM μ n n = (-1) ^ l.length * ∫ X, ex0 (fun g => κ g.val * W σ l F g) X ∂muM μ n n := by
  induction l with
  | nil => intro F _; simp [W]
  | cons a l ih =>
    intro F hF
    obtain ⟨κ', h1, h2⟩ := exists_testFunction_derivativeWord_eq σ l hκ
    rw [W_cons, h2, step μ h1 hF]
    have e : (fun g : GL (Fin n) 𝕜 => κ' g.val * pd (σ a) a F g) = fun g => W σ l (fun y => κ y.val) g * pd (σ a) a F g := by
      rw [h2]
    rw [e, ih ((hp 𝕜 n _ hF).1 _ _), W_comm hp σ l hF, W_cons, List.length_cons, pow_succ]
    ring

theorem extendZero_sum_mul {ι : Type} (s : Finset ι) (c : ι → ℂ) (A : ι → GL (Fin n) 𝕜 → ℂ) (f : GL (Fin n) 𝕜 → ℂ) (X : Mx n 𝕜) :
    ex0 (fun g => (∑ i ∈ s, c i * A i g) * f g) X = ∑ i ∈ s, c i * ex0 (fun g => A i g * f g) X := by
  by_cases h : IsUnit (of X)
  · simp only [ex0, dif_pos h, Finset.sum_mul, mul_assoc]
  · simp [ex0, dif_neg h]

theorem extendZero_mul_sum {ι : Type} (s : Finset ι) (c : ι → ℂ) (A : ι → GL (Fin n) 𝕜 → ℂ) (f : GL (Fin n) 𝕜 → ℂ) (X : Mx n 𝕜) :
    ex0 (fun g => f g * ∑ i ∈ s, c i * A i g) X = ∑ i ∈ s, c i * ex0 (fun g => f g * A i g) X := by
  by_cases h : IsUnit (of X)
  · simp only [ex0, dif_pos h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp [ex0, dif_neg h]

theorem main : GeneralLinearForms.ArchimedeanModels.PartialDerivativeRulesOnGroup → GeneralLinearForms.ArchimedeanModels.DetDerivIntegrationByParts := by
  intro hp 𝕜 _ _ _ μ n β f hμ hβ hβs hf
  have := hμ
  have hκ : IsSmoothCompactSupportKernel β := ⟨hβ, hβs⟩
  have iL : ∀ σ : Equiv.Perm (Fin n), Integrable (fun X => ex0 (fun g => W σ (List.finRange n) (fun y => β y.val) g * f g) X) (muM μ n n) := fun σ => by
    obtain ⟨κ', h1, h2⟩ := exists_testFunction_derivativeWord_eq σ (List.finRange n) hκ
    rw [h2]; simp only [extendByZero_kernel_mul]
    exact int1 μ κ' h1.1 f (continuous_of_smoothGL hf)
  have iR : ∀ σ : Equiv.Perm (Fin n), Integrable (fun X => ex0 (fun g => β g.val * W σ (List.finRange n) f g) X) (muM μ n n) := fun σ => by
    simp only [extendByZero_kernel_mul]
    exact int1 μ β hβ _ (continuous_of_smoothGL (smooth_derivativeWord hp σ _ hf))
  have eL : ∀ X, ex0 (fun g => partialDerivDet (fun y => β y.val) g * f g) X = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * ex0 (fun g => W σ (List.finRange n) (fun y => β y.val) g * f g) X :=
    fun X => extendZero_sum_mul _ _ _ _ X
  have eR : ∀ X, ex0 (fun g => β g.val * partialDerivDet f g) X = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * ex0 (fun g => β g.val * W σ (List.finRange n) f g) X :=
    fun X => extendZero_mul_sum _ _ _ _ X
  simp only [eL, eR]
  rw [integral_finset_sum _ fun σ _ => (iL σ).const_mul _, integral_finset_sum _ fun σ _ => (iR σ).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, integral_const_mul, iter μ hp σ _ hκ hf, List.length_finRange]
  ring

end GeneralLinearForms.Proofs₂.LieIntegrationByParts
