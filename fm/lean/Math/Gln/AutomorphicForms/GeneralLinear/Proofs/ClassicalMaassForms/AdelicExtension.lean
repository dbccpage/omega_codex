import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassAdelicExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

theorem mapZ {n : ℕ} (σ : SpecialLinearGroup (Fin n) ℤ) :
    GeneralLinearGroup.map (algebraMap ℚ ℝ) (SpecialLinearGroup.mapGL ℚ σ) = integralToRealGL σ := by
  ext i j
  simp [SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe]

theorem main : GodementJacquet.RealPlaceAdelicEmbedding → ClassicalMaassForms.St_q0 → ClassicalMaassForms.St_y1 → ClassicalMaassForms.St_y2 → ClassicalMaassForms.St_ext := by
  intro glR q0 y1 y2 n τ R N φ hN hφ
  obtain ⟨e, -⟩ := glR ℚ τ
  obtain ⟨Y1, Ym, Yi, -⟩ := y1 n τ e R N
  have hr := (q0 n τ e).2.2.2.2.2.1
  have key : ∀ (g : G ℚ n) γ γ', MemAdelicCongruenceGroup τ R N (rat γ * g) → MemAdelicCongruenceGroup τ R N (rat γ' * g) →
      φ (gr τ (rat γ' * g)) = φ (gr τ (rat γ * g)) := by
    intro g γ γ' h h'
    have e1 : (rat (γ' * γ⁻¹) : G ℚ n) = (rat γ' * g) * (rat γ * g)⁻¹ := by
      rw [map_mul, map_inv]; group
    have hY : MemAdelicCongruenceGroup τ R N (rat (γ' * γ⁻¹)) := by rw [e1]; exact Ym _ _ h' (Yi _ h)
    obtain ⟨σ, hσ, hG⟩ := (y2 n τ R N _ hN).1 hY
    have e2 : (rat γ' * g : G ℚ n) = rat (γ' * γ⁻¹) * (rat γ * g) := by
      rw [map_mul, map_inv]; group
    rw [e2, map_mul, hr, hσ, mapZ, hφ σ hG]
  refine ⟨fun g => if h : ∃ γ, MemAdelicCongruenceGroup τ R N (rat γ * g) then φ (gr τ (rat h.choose * g)) else 0, ?_, ?_, ?_⟩
  · intro γ g _
    by_cases h : ∃ γ', MemAdelicCongruenceGroup τ R N (rat γ' * g)
    · obtain ⟨γ', h'⟩ := h
      have h1 : ∃ γ₁, MemAdelicCongruenceGroup τ R N (rat γ₁ * g) := ⟨γ', h'⟩
      have h2 : ∃ γ₁, MemAdelicCongruenceGroup τ R N (rat γ₁ * (rat γ * g)) := ⟨γ' * γ⁻¹, by
        rw [map_mul, map_inv]; simpa [mul_assoc] using h'⟩
      simp only [dif_pos h1, dif_pos h2]
      have c2 := h2.choose_spec
      rw [← mul_assoc, ← map_mul] at c2 ⊢
      exact key g _ _ h1.choose_spec c2
    · have h2 : ¬ ∃ γ₁, MemAdelicCongruenceGroup τ R N (rat γ₁ * (rat γ * g)) := by
        rintro ⟨γ₁, h₁⟩
        exact h ⟨γ₁ * γ, by rw [map_mul, mul_assoc]; exact h₁⟩
      simp only [dif_neg h, dif_neg h2]
  · intro y hy
    have h1 : ∃ γ₁, MemAdelicCongruenceGroup τ R N (rat γ₁ * y) := ⟨1, by simpa using hy⟩
    simp only [dif_pos h1]
    have := key y 1 _ (by simpa using hy) h1.choose_spec
    simpa using this
  · intro g hg
    exact dif_neg (by push Not; exact hg)

end GeneralLinearForms.Proofs₂.MaassAdelicExtension
