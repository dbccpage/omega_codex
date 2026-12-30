import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.IwasawaIntegral.IntegrationFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂ GeneralLinearForms.Proofs₂.ClassAdmissibilityAction

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem det_tri (b : Tri n → v.adicCompletion k) : (tri b).det = ∏ i, b (dgT i) := by
  rw [Matrix.det_of_upperTriangular (fun i j (hij : j < i) => by simp only [tri, of_apply]; rw [dif_neg (not_le.2 hij)])]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [tri, of_apply]
  rw [dif_pos le_rfl]; rfl

theorem pow_exp {x : ℝ} (hx : 0 < x) (i : ℕ) : ((x ^ i : ℝ) : ℂ) = exp (i * Real.log x) := by
  have : x ^ i = Real.exp (i * Real.log x) := by rw [Real.exp_nat_mul, Real.exp_log hx]
  rw [this, Complex.ofReal_exp]; push_cast; rfl

theorem triangular_integrand_pointwise_eq (Bs : AdeleComponentProperties k) (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (w : ℂ) {y : GL (Fin n) (v.adicCompletion k)} (hy : y ∈ KO v n) (b : Tri n → v.adicCompletion k) :
    ((∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) * LocalZetaIntegrand₃ Λ Ψ w (of.symm (tri b * y.val)) =
      ex0 (fun g => Λ (g * y)) (of.symm (tri b)) * Ψ (of.symm (tri b * y.val)) * ∏ i : Fin n, exp ((w + i.val) * Real.log ‖b (dgT i)‖) := by
  unfold LocalZetaIntegrand₃
  have e1 : ex0 Λ (of.symm (tri b * y.val)) = ex0 (fun g => Λ (g * y)) (of.symm (tri b)) := extendByZero_mul_right₃ Λ y (of.symm (tri b))
  have e2 : ‖(of (of.symm (tri b * y.val))).det‖ = ‖(tri b).det‖ := norm_det_mul_integralGL Bs hy (of.symm (tri b))
  rw [e1, e2]
  by_cases hu : IsUnit (of (of.symm (tri b)) : Matrix (Fin n) (Fin n) (v.adicCompletion k))
  · have d0 : (tri b).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    rw [det_tri] at d0 ⊢
    have b0 : ∀ i, b (dgT i) ≠ 0 := fun i => (Finset.prod_ne_zero_iff.1 d0) i (Finset.mem_univ i)
    have np : ∀ i, 0 < ‖b (dgT i)‖ := fun i => norm_pos_iff.2 (b0 i)
    have e3 : exp (w * Real.log ‖∏ i, b (dgT i)‖) = ∏ i : Fin n, exp (w * Real.log ‖b (dgT i)‖) := by
      rw [norm_prod, Real.log_prod (fun i _ => (np i).ne'), ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum]
    have e4 : ((∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) = ∏ i : Fin n, exp (i.val * Real.log ‖b (dgT i)‖) := by
      push_cast
      exact Finset.prod_congr rfl fun i _ => by
        have := pow_exp (np i) i.val
        push_cast at this
        exact this
    have e5 : ∀ i : Fin n, exp ((w + i.val) * Real.log ‖b (dgT i)‖) = exp (i.val * Real.log ‖b (dgT i)‖) * exp (w * Real.log ‖b (dgT i)‖) := fun i => by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [e5]
    rw [e3, e4, Finset.prod_mul_distrib]
    ring
  · have : ex0 (fun g => Λ (g * y)) (of.symm (tri b)) = 0 := by unfold ex0; rw [dif_neg hu]
    rw [this]; simp

theorem continuous_triangular_mul (y : GL (Fin n) (v.adicCompletion k)) : Continuous fun b : Tri n → v.adicCompletion k => (of.symm (tri b * y.val) : Mx n (v.adicCompletion k)) := by
  have c1 : Continuous fun b : Tri n → v.adicCompletion k => (tri b : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := by
    refine continuous_matrix fun a c => ?_
    simp only [tri, of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  exact (c1.matrix_mul continuous_const : Continuous fun b : Tri n → v.adicCompletion k => tri b * y.val)

theorem tri_bd (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {y : GL (Fin n) (v.adicCompletion k)} (hy : y ∈ KO v n) (b : Tri n → v.adicCompletion k) {R : ℝ} (R0 : 0 ≤ R)
    (h : ‖(of.symm (tri b * y.val) : Mx n (v.adicCompletion k))‖ ≤ R) : ‖b‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg R0).2 fun p => ?_
  have e : tri b = (tri b * y.val) * y⁻¹.val := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e2 : b p = tri b p.1.1 p.1.2 := by
    simp only [tri, of_apply]; rw [dif_pos p.2]
  rw [e2, e, Matrix.mul_apply]
  refine norm_sum_le_ultrametric Bs _ _ R0 fun d _ => ?_
  rw [norm_mul]
  have h1 : ‖(tri b * y.val) p.1.1 d‖ ≤ R :=
    ((norm_le_pi_norm ((of.symm (tri b * y.val) : Mx n (v.adicCompletion k)) p.1.1) d).trans (norm_le_pi_norm (of.symm (tri b * y.val) : Mx n (v.adicCompletion k)) p.1.1)).trans h
  calc _ ≤ R * 1 := mul_le_mul h1 ((C.ko v y).1 hy d p.1.2).2 (norm_nonneg _) R0
    _ = R := mul_one R

end GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
