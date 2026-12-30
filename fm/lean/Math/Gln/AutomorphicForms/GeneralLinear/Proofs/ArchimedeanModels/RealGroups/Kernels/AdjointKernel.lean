import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelsOnClasses

open Complex MeasureTheory Matrix
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Proofs₂.AdjointKernel
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet

theorem main : GroupIntegralInversionInvariant → AdjointKernelIntegrable := by
  intro integral_inv₂ 𝕜 _ _ _ μ n F hμ hF
  refine ⟨Complex.continuous_conj.comp (hF.1.comp continuous_inv), fun r => ?_⟩
  have hbn : ∀ x : GL (Fin n) 𝕜, bn x⁻¹ = bn x := by
    intro x
    unfold bn
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    show ‖x⁻¹.val a b‖ + ‖x⁻¹.inv a b‖ = ‖x.val a b‖ + ‖x.inv a b‖
    rw [add_comm]; rfl
  have h1 : IGc μ fun x => conj (F x) * (bn x ^ r : ℝ) := by
    have h0 := hF.2 r
    unfold IGc at h0 ⊢
    have e : (fun x : Mx n 𝕜 => ex0 (fun x => conj (F x) * ((bn x ^ r : ℝ) : ℂ)) x / ((md (of x).det ^ n : ℝ) : ℂ)) =
        fun x => conj (ex0 (fun x => F x * ((bn x ^ r : ℝ) : ℂ)) x / ((md (of x).det ^ n : ℝ) : ℂ)) := by
      funext x
      unfold ex0
      split_ifs <;> simp
    have h2 : Integrable (fun x : Mx n 𝕜 => conj (ex0 (fun x => F x * ((bn x ^ r : ℝ) : ℂ)) x / ((md (of x).det ^ n : ℝ) : ℂ))) (muM μ n n) := by
      have h0' : Integrable (fun x : Mx n 𝕜 => ex0 (fun x => F x * ((bn x ^ r : ℝ) : ℂ)) x / ((md (of x).det ^ n : ℝ) : ℂ)) (muM μ n n) := by
        simpa using h0
      exact h0'.congr' (Complex.continuous_conj.comp_aestronglyMeasurable h0'.1) (Filter.Eventually.of_forall fun x => by simp)
    rw [← e] at h2
    simpa using h2
  have h3 := (integral_inv₂ 𝕜 μ n (fun x => conj (F x) * (bn x ^ r : ℝ)) hμ).2.2 h1
  simpa only [hbn] using h3

end GeneralLinearForms.Proofs₂.AdjointKernel
