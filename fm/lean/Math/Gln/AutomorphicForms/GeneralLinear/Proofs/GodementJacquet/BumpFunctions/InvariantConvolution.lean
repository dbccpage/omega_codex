import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PolynomialVectors.ConvolutionIntegrands
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.ConvolutionOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BumpConvolutionApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.ZetaCutoffLimit (TA int_left)
open GeneralLinearForms.GodementJacquet.PolynomialVectorDensity (uf continuousAt_unitFun extendByZero_mul_eq_unitFun_mul integ)

variable {n : ℕ}

def RightMulMatrix (A : Matrix (Fin n) (Fin n) ℝ) (x : Mx n ℝ) : Mx n ℝ := of.symm (of x * A)

theorem continuous_rightMulMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (RightMulMatrix A) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [RightMulMatrix, Matrix.of_symm_apply, Matrix.mul_apply, Matrix.of_apply]
  exact continuous_finsetSum _ fun c _ => by fun_prop

theorem TB_inv_TB_cancel (κ : GL (Fin n) ℝ) (x : Mx n ℝ) : RightMulMatrix (κ⁻¹ : GL (Fin n) ℝ).val (RightMulMatrix κ.val x) = x := by
  simp only [RightMulMatrix, Equiv.apply_symm_apply, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]; rfl

theorem TB_TB_inv_cancel (κ : GL (Fin n) ℝ) (x : Mx n ℝ) : RightMulMatrix κ.val (RightMulMatrix (κ⁻¹ : GL (Fin n) ℝ).val x) = x := by
  simp only [RightMulMatrix, Equiv.apply_symm_apply, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]; rfl

def eB (κ : GL (Fin n) ℝ) : Mx n ℝ ≃ᵐ Mx n ℝ where
  toFun := RightMulMatrix κ.val
  invFun := RightMulMatrix (κ⁻¹ : GL (Fin n) ℝ).val
  left_inv := TB_inv_TB_cancel κ
  right_inv := TB_TB_inv_cancel κ
  measurable_toFun := (continuous_rightMulMatrix _).measurable
  measurable_invFun := (continuous_rightMulMatrix _).measurable

theorem int_right (hlin : St_lin) (hL : Lc volume OO PolynomialGaussianFunctions) (κ : GL (Fin n) ℝ) (hdet : ‖κ.val.det‖ = 1) (H : Mx n ℝ → ℂ) :
    ∫ x, H (RightMulMatrix κ.val x) ∂muM volume n n = ∫ x, H x ∂muM volume n n := by
  have hmap := (((hlin ℝ volume OO PolynomialGaussianFunctions hL).2 n n).2.2.2 κ)
  rw [hdet, inv_one, one_pow, ENNReal.ofReal_one, one_smul] at hmap
  have := integral_map_equiv (eB κ) H (μ := muM volume n n)
  rw [show ((eB κ : Mx n ℝ → Mx n ℝ)) = fun x => of.symm (of x * κ.val) from rfl, hmap] at this
  exact this.symm

theorem extendByZero_apply_val₂ (f : GL (Fin n) ℝ → ℂ) (y : GL (Fin n) ℝ) : ex0 f (of.symm y.val) = f y := by
  unfold ex0
  have h : IsUnit (of (of.symm y.val)) := y.isUnit
  rw [dif_pos h]
  congr 1
  exact Units.ext rfl

theorem extendByZero_of_not_isUnit₄ (f : GL (Fin n) ℝ → ℂ) (x : Mx n ℝ) (h : ¬ IsUnit (of x)) : ex0 f x = 0 := by
  unfold ex0; rw [dif_neg h]

theorem rot {H : Type} [Group H] (hlin : St_lin) (hL : Lc volume OO PolynomialGaussianFunctions) (j : GL (Fin n) ℝ →* H) (φ u : H → ℂ) (β : Mx n ℝ → ℝ)
    (hinv : ∀ o : Matrix (Fin n) (Fin n) ℝ, o * oᵀ = 1 → ∀ x, β (of.symm (oᵀ * of x * o)) = β x)
    (hφ : IsSpecialOrthogonalInvariant j φ) (hu : Cnv volume j (fun x => (β x : ℂ)) φ u) : IsSpecialOrthogonalInvariant j u := by
  intro o ho hd g
  rw [hu, hu]
  have hoi : (o⁻¹ : GL (Fin n) ℝ).val = o.valᵀ := Units.inv_eq_of_mul_eq_one_right ho
  have hto : o.valᵀ * o.val = 1 := by rw [← hoi]; exact Units.inv_mul o
  have hdi : (o⁻¹ : GL (Fin n) ℝ).val.det = 1 := by rw [hoi, Matrix.det_transpose, hd]
  have e1 := int_left hlin hL o (by rw [hd]; simp) (fun x => ex0 (fun y => φ (g * j y)) x * (β x : ℂ))
  have e2 := int_right hlin hL o⁻¹ (by rw [hdi]; simp)
    (fun x => ex0 (fun y => φ (g * j y)) (TA o.val x) * (β (TA o.val x) : ℂ))
  rw [← e1, ← e2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ex0 (fun y => φ (g * j o * j y)) x * (β x : ℂ) = ex0 (fun y => φ (g * j y)) (TA o.val (RightMulMatrix (o⁻¹ : GL (Fin n) ℝ).val x)) *
    (β (TA o.val (RightMulMatrix (o⁻¹ : GL (Fin n) ℝ).val x)) : ℂ)
  have hb : β (TA o.val (RightMulMatrix (o⁻¹ : GL (Fin n) ℝ).val x)) = β x := by
    have := hinv o.valᵀ (by rw [Matrix.transpose_transpose]; exact hto) x
    rw [Matrix.transpose_transpose] at this
    rw [← this, hoi]
    simp only [TA, RightMulMatrix, Equiv.apply_symm_apply, Matrix.mul_assoc]
  rw [hb]
  congr 1
  by_cases h : IsUnit (of x)
  · obtain ⟨y, hy⟩ := h
    have hx : x = of.symm y.val := by rw [hy]; rfl
    have hT : TA o.val (RightMulMatrix (o⁻¹ : GL (Fin n) ℝ).val x) = of.symm (o * y * o⁻¹ : GL (Fin n) ℝ).val := by
      rw [hx]; simp only [TA, RightMulMatrix, Equiv.apply_symm_apply, Units.val_mul, Matrix.mul_assoc]
    rw [hT, extendByZero_apply_val₂, hx, extendByZero_apply_val₂, map_mul, map_mul, ← mul_assoc, ← mul_assoc]
    refine (hφ o⁻¹ ?_ hdi _).symm
    rw [hoi, Matrix.transpose_transpose]; exact hto
  · rw [extendByZero_of_not_isUnit₄ _ _ h, extendByZero_of_not_isUnit₄]
    rintro ⟨z, hz⟩
    refine h ⟨o⁻¹ * z * o, ?_⟩
    rw [Units.val_mul, Units.val_mul, hz]
    simp only [TA, RightMulMatrix, Equiv.apply_symm_apply]
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem int_b (β : Mx n ℝ → ℝ) (hc : Cpt (fun x => (β x : ℂ))) : Integrable β (muM volume n n) := by
  have h := (hc.1.integrable_of_hasCompactSupport (μ := muM volume n n) hc.2.1).re
  exact h

theorem norm_extendByZero_le₂ (F : GL (Fin n) ℝ → ℂ) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) (x : Mx n ℝ) : ‖ex0 F x‖ ≤ B := by
  by_cases h : IsUnit (of x)
  · unfold ex0; rw [dif_pos h]; exact hB _
  · rw [extendByZero_of_not_isUnit₄ _ _ h, norm_zero]; exact (norm_nonneg _).trans (hB 1)

theorem bound (F : GL (Fin n) ℝ → ℂ) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) (β : Mx n ℝ → ℝ) (hc : Cpt (fun x => (β x : ℂ)))
    (h0 : ∀ x, 0 ≤ β x) (h1 : ∫ x, β x ∂muM volume n n = 1) : ‖∫ x, ex0 F x * (β x : ℂ) ∂muM volume n n‖ ≤ B := by
  have := norm_integral_le_of_norm_le (μ := muM volume n n) (f := fun x => ex0 F x * (β x : ℂ)) (g := fun x => B * β x)
    ((int_b β hc).const_mul B) (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 x)]
      exact mul_le_mul_of_nonneg_right (norm_extendByZero_le₂ F B hB x) (h0 x))
  rwa [integral_const_mul, h1, mul_one] at this

theorem lim (F : GL (Fin n) ℝ → ℂ) (hF : Continuous F) (β : ℕ → Mx n ℝ → ℝ) (hc : ∀ i, Cpt (fun x => (β i x : ℂ)))
    (h0 : ∀ i x, 0 ≤ β i x) (h1 : ∀ i, ∫ x, β i x ∂muM volume n n = 1)
    (hs : ∀ i x, β i x ≠ 0 → ∀ a b, |(of x - 1) a b| ≤ 1 / ((i : ℝ) + 1)) :
    Tendsto (fun i => ∫ x, ex0 F x * (β i x : ℂ) ∂muM volume n n) atTop (𝓝 (F 1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let x0 : Mx n ℝ := of.symm (1 : Matrix (Fin n) (Fin n) ℝ)
  have hu0 : IsUnit (of x0) := isUnit_one
  have hx0 : uf x0 = 1 := by
    unfold uf; rw [dif_pos hu0]; exact Units.ext rfl
  have hca : ContinuousAt (fun x => F (uf x)) x0 := hF.continuousAt.comp (continuousAt_unitFun x0 hu0)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hca (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine ⟨N, fun i hi => ?_⟩
  have hi' : 1 / ((i : ℝ) + 1) ≤ δ / 2 := by
    refine le_trans ?_ hN.le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hi)
  have hone : ∫ x, F 1 * (β i x : ℂ) ∂muM volume n n = F 1 := by
    rw [integral_const_mul, integral_complex_ofReal, h1]; simp
  rw [dist_eq_norm]
  rw [← hone]
  have hI2 : Integrable (fun x => F 1 * (β i x : ℂ)) (muM volume n n) :=
    ((hc i).1.integrable_of_hasCompactSupport (hc i).2.1).const_mul (F 1)
  rw [← integral_sub (integ F hF _ (hc i)) hI2]
  have := norm_integral_le_of_norm_le (μ := muM volume n n) (f := fun x => ex0 F x * (β i x : ℂ) - F 1 * (β i x : ℂ))
    (g := fun x => ε / 2 * β i x) ((int_b (β i) (hc i)).const_mul _) (Eventually.of_forall fun x => by
      rw [extendByZero_mul_eq_unitFun_mul F _ (hc i) x, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 i x)]
      by_cases hb : β i x = 0
      · rw [hb]; simp
      · refine mul_le_mul_of_nonneg_right ?_ (h0 i x)
        have hdx : dist x x0 < δ := by
          refine lt_of_le_of_lt ?_ (half_lt_self hδ)
          refine (dist_pi_le_iff (half_pos hδ).le).2 fun a => (dist_pi_le_iff (half_pos hδ).le).2 fun b => ?_
          rw [Real.dist_eq]
          exact (hs i x hb a b).trans hi'
        have := hd hdx
        rw [hx0, dist_eq_norm] at this
        exact this.le)
  rw [integral_const_mul, h1, mul_one] at this
  exact lt_of_le_of_lt this (half_lt_self hε)

end GeneralLinearForms.GodementJacquet.BumpConvolutionApproximation
