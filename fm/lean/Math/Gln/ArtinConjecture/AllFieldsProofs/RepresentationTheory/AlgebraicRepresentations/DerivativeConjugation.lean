import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.DerivativeDefs
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open scoped Matrix Classical
open Filter Topology

namespace ArtinAllFieldsLemmas.AdjointEquivariance
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosD

variable {n d : ℕ}

def vec (A : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n → ℂ := fun p => A p.1 p.2

def rat (N : ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ) (x : Fin n × Fin n → ℂ) : ℂ :=
  MvPolynomial.eval x P * (((Matrix.of fun i j => x (i, j)).det) ^ N)⁻¹

theorem eval_diff (P : MvPolynomial (Fin n × Fin n) ℂ) :
    Differentiable ℂ (fun x : Fin n × Fin n → ℂ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact differentiable_const c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

theorem det_diff :
    Differentiable ℂ (fun x : Fin n × Fin n → ℂ => (Matrix.of fun i j => x (i, j)).det) := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  fun_prop

theorem rat_diff (N : ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ) :
    DifferentiableAt ℂ (rat N P) (vec (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have h1 : (Matrix.of fun i j => vec (1 : Matrix (Fin n) (Fin n) ℂ) (i, j)).det = 1 := by
    exact Matrix.det_one
  refine DifferentiableAt.mul (eval_diff P).differentiableAt ?_
  refine DifferentiableAt.inv ((det_diff.differentiableAt).pow N) ?_
  rw [h1, one_pow]; exact one_ne_zero

theorem rat_line (N : ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun s : ℂ => rat N P (vec (1 + s • X)))
      (fderiv ℂ (rat N P) (vec (1 : Matrix (Fin n) (Fin n) ℂ)) (vec X)) 0 := by
  have hl : HasDerivAt (fun s : ℂ => vec (1 + s • X)) (vec X) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const (vec X)).const_add (vec (1 : Matrix (Fin n) (Fin n) ℂ))
    rw [one_smul] at h
    exact h
  exact (rat_diff N P).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)

theorem gE_ev (k l : Fin n) :
    ∀ᶠ s in 𝓝 (0 : ℂ), (gE k l s).val = 1 + s • Matrix.single k l (1 : ℂ) := by
  have hc : Continuous fun s : ℂ => (1 + s • Matrix.single k l (1 : ℂ)).det := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (show _ ≠ (0 : ℂ) by simp)] with s hs
  rw [gE, dif_pos (isUnit_iff_ne_zero.2 hs)]
  rfl

theorem det_ne (g : GL (Fin n) ℂ) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem fderiv_vec_eq_sum_single (N : ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℂ (rat N P) (vec (1 : Matrix (Fin n) (Fin n) ℂ)) (vec X) =
      ∑ p, ∑ q, X p q *
        fderiv ℂ (rat N P) (vec (1 : Matrix (Fin n) (Fin n) ℂ)) (vec (Matrix.single p q (1 : ℂ))) := by
  conv_lhs => rw [show vec X = ∑ p, ∑ q, X p q • vec (Matrix.single p q (1 : ℂ)) by
    funext r
    simp [vec, Matrix.single_apply, ite_and]]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem main (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (N : ℕ)
    (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ)
    (hP : ∀ g i j, ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j))
    (g : GL (Fin n) ℂ) (k l : Fin n) :
    ξ g * derivElementaryMatrix ξ k l * ξ g⁻¹ = ∑ p, ∑ q, cjE g k l p q • derivElementaryMatrix ξ p q := by
  have hR : ∀ (x : GL (Fin n) ℂ) i j, ξ x i j = rat N (P i j) (vec x.val) := fun x i j => by
    show _ = MvPolynomial.eval (fun p => x.val p.1 p.2) (P i j) * (x.val.det ^ N)⁻¹
    rw [← hP x i j, mul_inv_cancel_right₀ (pow_ne_zero N (det_ne x))]
  have hd : ∀ p q i j, HasDerivAt (fun s : ℂ => ξ (gE p q s) i j)
      (fderiv ℂ (rat N (P i j)) (vec (1 : Matrix (Fin n) (Fin n) ℂ))
        (vec (Matrix.single p q (1 : ℂ)))) 0 := fun p q i j =>
    (rat_line N (P i j) _).congr_of_eventuallyEq ((gE_ev p q).mono fun s hs => by
      simp only [hR, hs])
  have hE : ∀ p q i j, derivElementaryMatrix ξ p q i j = fderiv ℂ (rat N (P i j))
      (vec (1 : Matrix (Fin n) (Fin n) ℂ)) (vec (Matrix.single p q (1 : ℂ))) :=
    fun p q i j => (hd p q i j).deriv
  ext r c
  have h1 : HasDerivAt (fun s : ℂ => (ξ g * ξ (gE k l s) * ξ g⁻¹) r c)
      ((ξ g * derivElementaryMatrix ξ k l * ξ g⁻¹) r c) 0 := by
    simp only [Matrix.mul_apply, hE]
    exact HasDerivAt.fun_sum fun b _ => HasDerivAt.mul_const
      (HasDerivAt.fun_sum fun a _ => (hd k l a b).const_mul (ξ g r a)) _
  have h2 : HasDerivAt (fun s : ℂ => (ξ g * ξ (gE k l s) * ξ g⁻¹) r c)
      (fderiv ℂ (rat N (P r c)) (vec (1 : Matrix (Fin n) (Fin n) ℂ)) (vec (cjE g k l))) 0 :=
    (rat_line N (P r c) _).congr_of_eventuallyEq ((gE_ev k l).mono fun s hs => by
      show (ξ g * ξ (gE k l s) * ξ g⁻¹) r c = _
      rw [← map_mul, ← map_mul, hR]
      simp only [Units.val_mul, hs, cjE, mul_add, add_mul, mul_one, Units.mul_inv,
        Matrix.mul_smul, Matrix.smul_mul])
  rw [h1.unique h2, fderiv_vec_eq_sum_single]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hE]

end ArtinAllFieldsLemmas.AdjointEquivariance

theorem ArtinAllFieldsProofs.P3_11.derivativeConj_holds : ArtinAllFieldsProofs.P3_11.DerivativeConj := by
  unfold ArtinAllFieldsProofs.P3_11.DerivativeConj
  intro n d ξ lam h g k l
  obtain ⟨⟨N, P, hP⟩, -⟩ := h
  exact ArtinAllFieldsLemmas.AdjointEquivariance.main ξ N P hP g k l
