import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PolynomialVectors.SignAveraging

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

def xe (f : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun e := fun j => xor (e j) (f j)
  invFun e := fun j => xor (e j) (f j)
  left_inv e := by funext j; simp
  right_inv e := by funext j; simp

theorem xe_eq_xor (f e : Fin n → Bool) : xe f e = fun j => xor (e j) (f j) := rfl

theorem xe_xe_cancel (f e : Fin n → Bool) : xe f (xe f e) = e := by funext j; simp [xe_eq_xor]

theorem signAverage_signType (ε : ℕ → ℕ) (P : Pol n) : HasDiagonalSignType ε (fun o => evM (avg ε P) o.val) := by
  intro t o ht _
  obtain ⟨f, rfl⟩ := of_sign t ht
  show evM (avg ε P) (dg (sv f) * o).val = chi ε f * evM (avg ε P) o.val
  rw [evalMatrix_signAverage, evalMatrix_signAverage]
  have h1 : ∀ e, dg (sv e) * (dg (sv f) * o) = dg (sv (xe f e)) * o := by
    intro e; rw [← mul_assoc, diagonalUnit_mul_eq_pointwise]; congr 2; funext i; rw [xe_eq_xor, sv_xor_eq_mul]
  simp_rw [h1]
  rw [Fintype.sum_equiv (xe f) _ (fun e' => ((2 : ℂ) ^ n)⁻¹ * (chi ε (xe f e'))⁻¹ * evM P (dg (sv e') * o).val)
    (fun e => by rw [xe_xe_cancel])]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [xe_eq_xor, chi_xor]
    have hf : (chi ε f)⁻¹ = chi ε f := by
      exact inv_eq_of_mul_eq_one_right (chi_sq ε f)
    rw [mul_inv, hf]; ring

theorem inv_sv_eq_self (e : Fin n → Bool) (i : Fin n) : (sv e i)⁻¹ = sv e i := by
  unfold sv; split_ifs <;> simp

theorem transposeInv_diagonalUnit_sign (e : Fin n → Bool) : transposeInverse₃ (dg (sv e)) = dg (sv e) := by
  apply Units.ext
  show (diagonal fun i => (((sv e i)⁻¹ : ℝˣ) : ℝ))ᵀ = diagonal fun i => ((sv e i : ℝˣ) : ℝ)
  rw [diagonal_transpose]; simp_rw [inv_sv_eq_self]

theorem avg_near (hwl : InverseTransposeLongWeylRules) (ε : ℕ → ℕ) (P : Pol n) (u : GL (Fin n) ℝ → ℂ) (hu : HasDiagonalSignType ε u) (δ : ℝ)
    (h : ∀ o : GL (Fin n) ℝ, transposeInverse₃ o = o → ‖u o - evM P o.val‖ < δ) :
    ∀ o : GL (Fin n) ℝ, transposeInverse₃ o = o → ‖u o - evM (avg ε P) o.val‖ < δ := by
  intro o ho
  have hK : ∀ e : Fin n → Bool, transposeInverse₃ (dg (sv e) * o) = dg (sv e) * o := by
    intro e
    rw [((hwl ℝ n).1 _ _).1, ho, transposeInv_diagonalUnit_sign]
  have hu' : ∀ e, u o = (chi ε e)⁻¹ * u (dg (sv e) * o) := by
    intro e
    rw [hu (sv e) o (norm_sv_eq_one e) ho]
    show u o = (chi ε e)⁻¹ * (chi ε e * u o)
    rw [← mul_assoc, inv_mul_cancel₀ (chi_ne ε e), one_mul]
  have hc : ((Finset.univ : Finset (Fin n → Bool)).card : ℂ) = (2 : ℂ) ^ n := by
    simp [Finset.card_univ]
  have hsum : u o - evM (avg ε P) o.val = ∑ e : Fin n → Bool,
      ((2 : ℂ) ^ n)⁻¹ * (chi ε e)⁻¹ * (u (dg (sv e) * o) - evM P (dg (sv e) * o).val) := by
    rw [evalMatrix_signAverage]
    have h2 : u o = ∑ e : Fin n → Bool, ((2 : ℂ) ^ n)⁻¹ * u o := by
      rw [Finset.sum_const, nsmul_eq_mul, hc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [hu' e]; ring
  rw [hsum]
  have hc' : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
    simp [Finset.card_univ]
  calc ‖∑ e : Fin n → Bool, ((2 : ℂ) ^ n)⁻¹ * (chi ε e)⁻¹ * (u (dg (sv e) * o) - evM P (dg (sv e) * o).val)‖
      ≤ ∑ e : Fin n → Bool, ‖((2 : ℂ) ^ n)⁻¹ * (chi ε e)⁻¹ * (u (dg (sv e) * o) - evM P (dg (sv e) * o).val)‖ :=
        norm_sum_le _ _
    _ < ∑ e : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * δ := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro e _
        rw [norm_mul, norm_mul, norm_inv, norm_inv, chi_norm, inv_one, mul_one, norm_pow]
        have h2 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [h2]
        exact mul_lt_mul_of_pos_left (h _ (hK e)) (by positivity)
    _ = δ := by
        rw [Finset.sum_const, nsmul_eq_mul, hc', ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

end
end GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
