import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.TwoBlockIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoBlockProductFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → SchwartzSlices → PartialFourierRapidDecay → GLProductIntegralConvergence → WeakEquationTwoVariables := by
  intro hch hpfa hpfb hgi 𝕜 _ _ _ μ hμ i l θ P₁ Q₁ P₂ Q₂ hθ hP₁ hQ₁ hP₂ _ E1 E2' X b₁ b₂
  haveI := hμ.1
  have kd := (hch 𝕜).2.2.2.2.2.2.2
  have c1 := two_block_integrand_aux hgi μ hμ.1 X (decay_schwartz X) θ hθ (fun t => P₁ (b₁ * t)) (fun t => P₂ (b₂ * t)) ((kd P₁ hP₁).2.2.1 b₁) ((kd P₂ hP₂).2.2.1 b₂) (((i : ℝ) - 1) / 2) (((l : ℝ) - 1) / 2) false false
  have c2 := two_block_integrand_aux hgi μ hμ.1 (FirstBlockFourierTransform μ X) (hpfb 𝕜 μ hμ i l X) θ hθ (fun t => Q₁ (b₁ / t)) (fun t => P₂ (b₂ * t)) ((kd Q₁ hQ₁).2.2.2.1 b₁) ((kd P₂ hP₂).2.2.1 b₂) (((i : ℝ) + 1) / 2) (((l : ℝ) - 1) / 2) true false
  simp only [Bool.false_eq_true, if_false, if_true] at c1 c2
  rw [iteratedGLIntegral_comm μ _ c1]
  have hB : (fun m₂ : GL (Fin l) 𝕜 => GeneralLinearIntegral μ fun m₁ : GL (Fin i) 𝕜 => X (m₁.val, m₂.val) * θ m₁ m₂ * (P₁ (b₁ * dt m₁) * P₂ (b₂ * dt m₂)) * (((md (dt m₁).val ^ (((i : ℝ) - 1) / 2) : ℝ) : ℂ) * ((md (dt m₂).val ^ (((l : ℝ) - 1) / 2) : ℝ) : ℂ))) =
      fun m₂ => GeneralLinearIntegral μ fun m₁ => FirstBlockFourierTransform μ X (m₁.val, m₂.val) * θ m₁⁻¹ m₂ * (Q₁ (b₁ / dt m₁) * P₂ (b₂ * dt m₂)) * (((md (dt m₁).val ^ (((i : ℝ) + 1) / 2) : ℝ) : ℂ) * ((md (dt m₂).val ^ (((l : ℝ) - 1) / 2) : ℝ) : ℂ)) := by
    funext m₂
    obtain ⟨Y, hY⟩ := (hpfa 𝕜 μ hμ.1 i l X).1 m₂.val
    have fe := E1 m₂ b₁ Y
    unfold FEa at fe
    simp only [one_mul, MonoidHom.id_apply] at fe
    have eF : ∀ y, MatrixFourierTransform₂ μ Y y = FirstBlockFourierTransform μ X (y, m₂.val) := fun y => by
      unfold FirstBlockFourierTransform; congr 1; funext m; exact hY m
    have L : (fun m₁ : GL (Fin i) 𝕜 => X (m₁.val, m₂.val) * θ m₁ m₂ * (P₁ (b₁ * dt m₁) * P₂ (b₂ * dt m₂)) * (((md (dt m₁).val ^ (((i : ℝ) - 1) / 2) : ℝ) : ℂ) * ((md (dt m₂).val ^ (((l : ℝ) - 1) / 2) : ℝ) : ℂ))) =
        fun m₁ => (Y m₁.val * θ m₁ m₂ * P₁ (b₁ * dt m₁) * ((md (dt m₁).val ^ (((i : ℝ) - 1) / 2) : ℝ) : ℂ)) * (P₂ (b₂ * dt m₂) * ((md (dt m₂).val ^ (((l : ℝ) - 1) / 2) : ℝ) : ℂ)) := by
      funext m₁
      have h : Y m₁.val = X (m₁.val, m₂.val) := hY _
      rw [h]; ring
    rw [L, glIntegral_mul_const, fe, ← glIntegral_mul_const]
    congr 1
    funext m₁
    have h : MatrixFourierTransform₂ μ Y m₁.val = FirstBlockFourierTransform μ X (m₁.val, m₂.val) := eF _
    rw [h]; ring
  rw [hB, ← iteratedGLIntegral_comm μ _ c2]
  congr 1
  funext m₁
  obtain ⟨Y, hY⟩ := (hpfa 𝕜 μ hμ.1 i l X).2 m₁.val
  have fe := E2' m₁⁻¹ b₂ Y
  unfold FEa at fe
  simp only [one_mul, MonoidHom.id_apply] at fe
  have eF : ∀ y, MatrixFourierTransform₂ μ Y y = BlockPairFourierTransform μ X (m₁.val, y) := fun y => by
    unfold BlockPairFourierTransform; congr 1; funext m; exact hY m
  have L : (fun m₂ : GL (Fin l) 𝕜 => FirstBlockFourierTransform μ X (m₁.val, m₂.val) * θ m₁⁻¹ m₂ * (Q₁ (b₁ / dt m₁) * P₂ (b₂ * dt m₂)) * (((md (dt m₁).val ^ (((i : ℝ) + 1) / 2) : ℝ) : ℂ) * ((md (dt m₂).val ^ (((l : ℝ) - 1) / 2) : ℝ) : ℂ))) =
      fun m₂ => (Y m₂.val * θ m₁⁻¹ m₂ * P₂ (b₂ * dt m₂) * ((md (dt m₂).val ^ (((l : ℝ) - 1) / 2) : ℝ) : ℂ)) * (Q₁ (b₁ / dt m₁) * ((md (dt m₁).val ^ (((i : ℝ) + 1) / 2) : ℝ) : ℂ)) := by
    funext m₂
    have h : Y m₂.val = FirstBlockFourierTransform μ X (m₁.val, m₂.val) := hY _
    rw [h]; ring
  rw [L, glIntegral_mul_const, fe, ← glIntegral_mul_const]
  congr 1
  funext m₂
  have h : MatrixFourierTransform₂ μ Y m₂.val = BlockPairFourierTransform μ X (m₁.val, m₂.val) := eF _
  rw [h]; ring

end GeneralLinearForms.Proofs₂.TwoBlockProductFunctionalEquation
