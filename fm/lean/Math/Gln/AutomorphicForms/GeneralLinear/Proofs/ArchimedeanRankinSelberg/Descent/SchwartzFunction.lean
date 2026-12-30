import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.SchwartzProduct

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentSchwartzFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

def pr1 : Mx 1 𝕜 →L[ℝ] 𝕜 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => 𝕜) 0).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Fin 1 → 𝕜) 0)

lemma pr1_eq_apply_zero_zero (A : Mx 1 𝕜) : pr1 A = A 0 0 := rfl

lemma norm_le_norm_pr1 (A : Mx 1 𝕜) : ‖A‖ ≤ ‖pr1 A‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro a
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, pr1_eq_apply_zero_zero]

def mm (l : ℕ) : (Fin l → Fin 1 → 𝕜) →L[ℝ] (Fin 1 → Fin l → 𝕜) →L[ℝ] Mx l 𝕜 :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun (C : Fin l → Fin 1 → 𝕜) (B : Fin 1 → Fin l → 𝕜) => (fun a b => C a 0 * B 0 b : Mx l 𝕜))
    (fun _ _ _ => by funext a b; simp [add_mul]) (fun _ _ _ => by funext a b; simp)
    (fun _ _ _ => by funext a b; simp [mul_add]) (fun _ _ _ => by funext a b; simp)) 1 (fun C B => by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro a
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro b
      show ‖C a 0 * B 0 b‖ ≤ _
      rw [norm_mul, one_mul]
      exact mul_le_mul ((norm_le_pi_norm (C a) 0).trans (norm_le_pi_norm C a)) ((norm_le_pi_norm (B 0) b).trans (norm_le_pi_norm B 0)) (norm_nonneg _) (norm_nonneg _))

lemma column_mul_row_apply (l : ℕ) (C : Fin l → Fin 1 → 𝕜) (B : Fin 1 → Fin l → 𝕜) (a b : Fin l) : mm (𝕜 := 𝕜) l C B a b = C a 0 * B 0 b := rfl

theorem main : FourBlockAssemblyMeasure → OpenCellBlockIdentities → SchwartzTensorProduct → ExistsDescentSchwartzFunction := by
  intro hbq hcalg hsten 𝕜 _ _ _ μ hμ l α ρ η Θ a1 a2 a3 r1 r2 e1 e2
  obtain ⟨⟨e, he⟩, -⟩ := hbq 𝕜 μ hμ 1 l
  obtain ⟨X, hX⟩ := abs hsten (pr1 (𝕜 := 𝕜)) norm_le_norm_pr1 (ContinuousLinearMap.lsmul ℝ 𝕜 : 𝕜 →L[ℝ] (Fin l → Fin 1 → 𝕜) →L[ℝ] (Fin l → Fin 1 → 𝕜))
    (fun z w v => by simp [smul_smul]) (fun v => by simp) (mm l) α ρ η Θ a1 a2 a3 r1 r2 e1 e2
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm X, fun τ u v h => ?_⟩
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, ← pr1_eq_apply_zero_zero τ, ← hX τ u v h, ((hcalg 𝕜 1 l u v).1 τ h).2.1]
  congr 1
  rw [ContinuousLinearEquiv.symm_apply_eq, he]
  congr 1
  · funext a b
    rw [Subsingleton.elim b 0]
    simp [Matrix.mul_apply, pr1_eq_apply_zero_zero, mul_comm]
  · funext a b
    simp [Matrix.mul_apply, column_mul_row_apply]

end GeneralLinearForms.Proofs₂.DescentSchwartzFunction
