import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasimirStatements
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace ParameterUniqueness
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem wd_symm {V U : LocalCorrespondence.WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, h1, h2⟩ := h
  have hl : (X⁻¹ : GL (Fin n) ℂ).val * X.val = 1 := by
    rw [← Units.val_mul]; simp
  have hr : X.val * (X⁻¹ : GL (Fin n) ℂ).val = 1 := by
    rw [← Units.val_mul]; simp
  have key : ∀ A B : Matrix (Fin n) (Fin n) ℂ, B * X.val = X.val * A →
      A * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * B := fun A B hAB => by
    calc A * (X⁻¹ : GL (Fin n) ℂ).val
        = (X⁻¹ : GL (Fin n) ℂ).val * (X.val * A) * (X⁻¹ : GL (Fin n) ℂ).val := by
          rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
      _ = (X⁻¹ : GL (Fin n) ℂ).val * B := by
          rw [← hAB, Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one]
  exact ⟨X⁻¹, key _ _ h1, fun w => key _ _ (h2 w)⟩

theorem wd_trans {V U T : LocalCorrespondence.WD x n} (h : V.Iso U) (h' : U.Iso T) : V.Iso T := by
  obtain ⟨X, h1, h2⟩ := h
  obtain ⟨Y, k1, k2⟩ := h'
  have key : ∀ A B C : Matrix (Fin n) (Fin n) ℂ, B * X.val = X.val * A → C * Y.val = Y.val * B →
      C * (Y * X).val = (Y * X).val * A := fun A B C hAB hBC => by
    rw [Units.val_mul, ← Matrix.mul_assoc, hBC, Matrix.mul_assoc, hAB, Matrix.mul_assoc]
  exact ⟨Y * X, key _ _ _ h1 k1, fun w => key _ _ _ (h2 w) (k2 w)⟩
end ParameterUniqueness

theorem tRq : TRq := by
  intro hU hE a ε rec hL F _ _ n π φ φ' h h'
  refine ⟨fun v => ?_, fun τ => hE F n π τ _ _ (h.2 τ) (h'.2 τ)⟩
  obtain ⟨σ, l, i⟩ := h.1 v
  obtain ⟨σ', l', i'⟩ := h'.1 v
  exact ParameterUniqueness.wd_trans (ParameterUniqueness.wd_symm i) (ParameterUniqueness.wd_trans ((hL.2.2.inj _ _ σ σ').1 (hU F n π v σ σ' l l')) i')
end AutomorphicRepComparison
end
