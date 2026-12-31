import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.PointwiseBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.IwasawaIntegralFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentGroup

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem modulus_pos_of_nonzero {t : 𝕜} (h : t ≠ 0) : 0 < md t := by
  unfold md; exact pow_pos (norm_pos_iff.mpr h) _

theorem norm_modulusPow_of_pos (t : 𝕜) (ht : 0 < md t) (s : ℂ) : ‖mp t s‖ = md t ^ s.re := by
  rw [mp, Complex.norm_exp, Real.rpow_def_of_pos ht]
  congr 1
  simp [mul_comm]

theorem modulus_mul_eq_mul (x y : 𝕜) : md (x * y) = md x * md y := by unfold md; rw [norm_mul, mul_pow]

theorem modulus_prod₅ (t : Fin n → 𝕜) : md (∏ i, t i) = ∏ i, md (t i) := by unfold md; rw [norm_prod, Finset.prod_pow]

theorem det_uni (y : GL (Fin n) 𝕜) (h : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun a b hab => by rw [h a b (le_of_lt hab)]; exact if_neg (ne_of_gt hab))]
  exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, if_pos rfl]

theorem modulus_det_iwasawa (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (y : GL (Fin n) 𝕜) (hy : Uni y) (T : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) :
    md (y * (dg T * o)).val.det = ∏ i, md (T i).val := by
  have h1 : ‖o.val.det‖ = 1 := ((hiw 𝕜 n).2.2.1 o ho).2.1
  have h2 : (dg T).val.det = ∏ i, (T i).val := by show (diagonal fun i => (T i).val).det = _; rw [det_diagonal]
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, det_uni y hy, one_mul, modulus_mul_eq_mul, h2, modulus_prod₅]
  have : md o.val.det = 1 := by unfold md; rw [h1, one_pow]
  rw [this, mul_one]

theorem one_add_norm_lastRow_le_prod (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (T : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) : 1 + ‖ArchimedeanWhittaker.lastRow₃ (dg T * o)‖ ≤ ∏ j, (1 + ‖(T j).val‖) := by
  refine le_trans ?_ (sum_le_prod Finset.univ (fun j => ‖(T j).val‖) fun _ => norm_nonneg _)
  gcongr
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun b => ?_
  unfold ArchimedeanWhittaker.lastRow₃
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  split_ifs
  · have e : (dg T * o).val a b = (T a).val * o.val a b := by
      rw [Units.val_mul]; show ((diagonal fun i => (T i).val) * o.val) a b = _; rw [diagonal_mul]
    rw [e, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((((hiw 𝕜 n).2.2.1 o ho).1 a b).1)
  · simp

theorem addChar_norm_eq_one₂ (x : 𝕜) : ‖ek x‖ = 1 := by unfold ek; rw [Complex.norm_exp]; simp

theorem norm_whittaker_unipotent_mul₃ (W : GL (Fin n) 𝕜 → ℂ) (hW : IsWhittakerTypeWithGauges 1 W) (u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) (g : GL (Fin n) 𝕜) : ‖W (nN u * g)‖ = ‖W g‖ := by
  rw [hW.2.1 _ _ (GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni u), norm_mul, addChar_norm_eq_one₂, one_mul]

theorem contF (Ψ : 𝓢(Mx n 𝕜, ℂ)) (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (s : ℂ) : Continuous fun x : GL (Fin n) 𝕜 => Ψ x.val * W x * mp x.val.det s := by
  have hd : Continuous fun x : GL (Fin n) 𝕜 => x.val.det := Units.continuous_val.matrix_det
  have hm : Continuous fun x : GL (Fin n) 𝕜 => md x.val.det := by unfold md; exact hd.norm.pow _
  have hne : ∀ x : GL (Fin n) 𝕜, md x.val.det ≠ 0 := fun x => (modulus_pos_of_nonzero ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero).ne'
  have hv : Continuous fun x : GL (Fin n) 𝕜 => (x.val : Matrix (Fin n) (Fin n) 𝕜) := Units.continuous_val
  have h1 : Continuous fun x : GL (Fin n) 𝕜 => Ψ x.val := Ψ.continuous.comp hv
  refine (h1.mul hW).mul ?_
  unfold mp
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hm.log hne)))

theorem gD {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) : gm (of.symm (diagonal t) : Mx n 𝕜) = dg fun i => Units.mk0 _ (h i) := by
  apply GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_eq
  show diagonal t = (dg fun i => Units.mk0 _ (h i)).val
  simp [dg]

end GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃
