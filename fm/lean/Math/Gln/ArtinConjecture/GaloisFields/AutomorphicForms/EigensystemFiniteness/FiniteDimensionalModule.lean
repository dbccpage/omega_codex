import Mathlib
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.B3fin

theorem quot_hom_fin {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) [Module.Finite ℂ (MvPolynomial σ ℂ ⧸ I)] :
    Finite ((MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] ℂ) :=
  (linearIndependent_algHom_toLinearMap ℂ (MvPolynomial σ ℂ ⧸ I) ℂ).finite

theorem chars_fin {σ A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] (φ : MvPolynomial σ ℂ →ₐ[ℂ] A) :
    {θ : σ → ℂ | ∀ t, φ t = 0 → eval θ t = 0}.Finite := by
  have : Module.Finite ℂ (MvPolynomial σ ℂ ⧸ RingHom.ker φ) :=
    Module.Finite.of_injective (Ideal.kerLiftAlg φ).toLinearMap (Ideal.kerLiftAlg_injective φ)
  have := quot_hom_fin (RingHom.ker φ)
  refine (Set.finite_range fun χ : (MvPolynomial σ ℂ ⧸ RingHom.ker φ) →ₐ[ℂ] ℂ =>
    fun i => χ (Ideal.Quotient.mk _ (X i))).subset ?_
  intro θ hθ
  refine ⟨Ideal.Quotient.liftₐ (RingHom.ker φ) (aeval θ) (fun t ht => ?_), funext fun i => ?_⟩
  · rw [aeval_eq_eval]
    exact hθ t ht
  · exact aeval_X θ i

theorem eigen_fin {σ : Type} (H : Type) [AddCommGroup H] [Module ℂ H] [Module (MvPolynomial σ ℂ) H]
    [IsScalarTower ℂ (MvPolynomial σ ℂ) H] [Module.Finite ℂ H] :
    {θ : σ → ℂ | ∃ x : H, x ≠ 0 ∧
      ∀ i, (X i : MvPolynomial σ ℂ) • x = (C (θ i) : MvPolynomial σ ℂ) • x}.Finite := by
  refine (chars_fin (Algebra.lsmul ℂ ℂ H : MvPolynomial σ ℂ →ₐ[ℂ] Module.End ℂ H)).subset ?_
  rintro θ ⟨x, hx, h⟩ t ht
  have all : ∀ t : MvPolynomial σ ℂ, t • x = (C (eval θ t) : MvPolynomial σ ℂ) • x := fun t => by
    induction t using MvPolynomial.induction_on with
    | C c => rw [eval_C]
    | add a b ha hb => rw [add_smul, ha, hb, map_add, C_add, add_smul]
    | mul_X a i ha => rw [mul_smul, h, smul_comm, ha, eval_mul, eval_X, C_mul, ← mul_smul, mul_comm]
  have e : t • x = 0 := LinearMap.congr_fun ht x
  rw [all t] at e
  by_contra hn
  apply hx
  have := congrArg ((C (eval θ t)⁻¹ : MvPolynomial σ ℂ) • ·) e
  simp only [smul_zero, ← mul_smul, ← C_mul, inv_mul_cancel₀ hn, C_1, one_smul] at this
  exact this

end ArtinGaloisProofs.B3fin
