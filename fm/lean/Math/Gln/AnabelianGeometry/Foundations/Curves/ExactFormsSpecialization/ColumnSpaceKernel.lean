import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.JacobianStatement
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.UnitFactorDeterminant

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem exists_mulVec_eq_of_kernel {Ω : Type} [Field Ω] {g q : ℕ}
    (μ : Matrix (Fin g × Fin q) (Fin g × Fin (q - 1)) Ω)
    (σ : Fin g × Fin (q - 1) → Fin g × Fin q) (T : Fin g → Fin g × Fin q)
    (hcov : ∀ ρ, (∃ k, σ k = ρ) ∨ ∃ r, T r = ρ) (hd : (μ.submatrix σ id).det ≠ 0)
    (v : Fin g × Fin q → Ω)
    (hN : ((μ.submatrix σ id).det • (Matrix.of fun r ρ => if ρ = T r then (1 : Ω) else 0) -
      (μ.submatrix T id) * (μ.submatrix σ id).adjugate *
        (Matrix.of fun k ρ => if ρ = σ k then (1 : Ω) else 0)) *ᵥ v = 0) :
    ∃ c, μ *ᵥ c = v := by
  set d := (μ.submatrix σ id).det with hdd
  set c := d⁻¹ • ((μ.submatrix σ id).adjugate *ᵥ (v ∘ σ)) with hc
  have hsel : ∀ {n : Type} [Fintype n] (S : n → Fin g × Fin q),
      (Matrix.of fun k ρ => if ρ = S k then (1 : Ω) else 0) *ᵥ v = v ∘ S := by
    intro n _ S; funext k; simp [Matrix.mulVec, dotProduct]
  refine ⟨c, ?_⟩
  funext ρ
  rcases hcov ρ with ⟨k, rfl⟩ | ⟨r, rfl⟩
  · have : (μ *ᵥ c) ∘ σ = (μ.submatrix σ id) *ᵥ c := by
      funext k'; simp [Matrix.mulVec, dotProduct]
    have h2 := congrFun this k
    simp only [Function.comp_apply] at h2
    rw [h2, hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hd, one_smul]
    rfl
  · have hr := congrFun hN r
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hsel, ← Matrix.mulVec_mulVec, hsel] at hr
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply] at hr
    have : (μ *ᵥ c) ∘ T = (μ.submatrix T id) *ᵥ c := by
      funext k'; simp [Matrix.mulVec, dotProduct]
    have h2 := congrFun this r
    simp only [Function.comp_apply] at h2
    have e : ((μ.submatrix T id * (μ.submatrix σ id).adjugate) *ᵥ (v ∘ σ)) r = d * v (T r) := by
      linear_combination -hr
    rw [h2, hc, Matrix.mulVec_smul, Pi.smul_apply, Matrix.mulVec_mulVec, smul_eq_mul, e, ← mul_assoc,
      inv_mul_cancel₀ hd, one_mul]

end PadicSections.G
