import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.TorusIntegral.RaySeriesClosure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrenceZetaShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrenceTranslateAction

variable {K : Type} [NormedField K] {n : ℕ}

def LeftMulHomeomorph₂ (h : GL (Fin n) K) : Mx n K ≃ₜ Mx n K where
  toFun x := of.symm (h.val * of x)
  invFun x := of.symm (h⁻¹.val * of x)
  left_inv x := by
    show of.symm (h⁻¹.val * (h.val * of x)) = x
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]; rfl
  right_inv x := by
    show of.symm (h.val * (h⁻¹.val * of x)) = x
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]; rfl
  continuous_toFun := (continuous_const.matrix_mul continuous_id : Continuous fun x : Matrix (Fin n) (Fin n) K => h.val * x)
  continuous_invFun := (continuous_const.matrix_mul continuous_id : Continuous fun x : Matrix (Fin n) (Fin n) K => h⁻¹.val * x)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.St_chr → ZetaIntegralRightTranslate := by
  intro hb _ _ lcF lcF2 lin _ k _ _ v μ hμ n H _ j Φ h e he Ψ hΨ
  have Bs := hb k
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have hq := q_gt v
  have q0 : (0 : ℝ) < q v := by linarith
  have nd : ‖h.val.det‖ = q v ^ (-e) := ((Bs.nrm v _).2.1 e).1 he
  have d0 : h.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
  refine ⟨⟨hΨ.1.comp_continuous (LeftMulHomeomorph₂ h⁻¹).continuous, hΨ.2.comp_homeomorph (LeftMulHomeomorph₂ h⁻¹)⟩, fun s g => ?_⟩
  have mp := ((lin (v.adicCompletion k) μ (KO v) (TsF _) (lcF2 k v μ hμ)).2 n n).2.2.1 h
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s - (n + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Mx n (v.adicCompletion k) → ℂ, F = fun x => (if h' : IsUnit (of x) then Φ (g * j h'.unit) else 0) * lt h⁻¹ Ψ x * exp (w * Real.log ‖(of x).det‖) := ⟨_, rfl⟩
  have I1 : ∫ x, F x ∂((muM μ n n).map fun x => of.symm (h.val * of x)) = ∫ x, F (of.symm (h.val * of x)) ∂muM μ n n := (LeftMulHomeomorph₂ h).measurableEmbedding.integral_map F
  have pt : ∀ x, F (of.symm (h.val * of x)) = exp (w * Real.log ‖h.val.det‖) * ((if h' : IsUnit (of x) then Φ (g * j h * j h'.unit) else 0) * Ψ x * exp (w * Real.log ‖(of x).det‖)) := fun x => by
    rw [hF]
    have l1 : lt h⁻¹ Ψ (of.symm (h.val * of x)) = Ψ x := by
      show Ψ (h⁻¹.val * (h.val * of x)) = Ψ x
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]; rfl
    beta_reduce
    rw [l1]
    by_cases hx : IsUnit (of x)
    · have hx' : IsUnit (of (of.symm (h.val * of x))) := h.isUnit.mul hx
      rw [dif_pos hx, dif_pos hx']
      have eu : hx'.unit = h * hx.unit := Units.ext rfl
      have dx : (of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hx).ne_zero
      have dd : (of (of.symm (h.val * of x))).det = h.val.det * (of x).det := Matrix.det_mul _ _
      rw [eu, map_mul, mul_assoc g, dd, norm_mul, Real.log_mul (norm_ne_zero_iff.2 d0) (norm_ne_zero_iff.2 dx)]
      push_cast
      rw [mul_add, Complex.exp_add]
      ring
    · have hx' : ¬ IsUnit (of (of.symm (h.val * of x))) := fun hh => hx (by
        have := h⁻¹.isUnit.mul hh
        have e : h⁻¹.val * of (of.symm (h.val * of x)) = of x := by
          show h⁻¹.val * (h.val * of x) = of x
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        rwa [e] at this)
      rw [dif_neg hx, dif_neg hx']
      simp
  have Z1 : LocalGodementJacquetZeta μ j (lt h⁻¹ Ψ) Φ s g = ∫ x, F x ∂muM μ n n := by unfold LocalGodementJacquetZeta; rw [hF, hw]
  have Z0 : LocalGodementJacquetZeta μ j Ψ Φ s (g * j h) = ∫ x, (if h' : IsUnit (of x) then Φ (g * j h * j h'.unit) else 0) * Ψ x * exp (w * Real.log ‖(of x).det‖) ∂muM μ n n := by unfold LocalGodementJacquetZeta; rw [hw]
  rw [mp, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at I1
  simp only [pt] at I1
  rw [integral_const_mul, ← Z0, ← Z1] at I1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (q v) := ⟨_, rfl⟩
  have qe : (q v : ℂ) = exp ℓ := by rw [hℓ, ← Complex.ofReal_exp, Real.exp_log q0]
  have sq : (√(q v) : ℂ) = exp (ℓ / 2) := by
    have : √(q v) = Real.exp (ℓ / 2) := by rw [Real.exp_half, hℓ, Real.exp_log q0]
    rw [this, Complex.ofReal_exp]; push_cast; rfl
  have qse : qs v s = exp (ℓ * -s) := by
    unfold qs
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast q0.ne'), ← Complex.ofReal_log q0.le, ← hℓ]
  have lg : Real.log ‖h.val.det‖ = -e * ℓ := by rw [nd, Real.log_zpow, hℓ]; push_cast; ring
  have pw : ((‖h.val.det‖⁻¹ ^ n : ℝ) : ℂ) = exp (e * n * ℓ) := by
    rw [nd]; push_cast
    rw [qe, ← Complex.exp_int_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have E0 : exp (w * Real.log ‖h.val.det‖) ≠ 0 := Complex.exp_ne_zero _
  have : LocalGodementJacquetZeta μ j Ψ Φ s (g * j h) = (exp (w * Real.log ‖h.val.det‖))⁻¹ * ((‖h.val.det‖⁻¹ ^ n : ℝ) : ℂ) * LocalGodementJacquetZeta μ j (lt h⁻¹ Ψ) Φ s g := by
    have I2 : ((‖h.val.det‖⁻¹ ^ n : ℝ) : ℂ) * LocalGodementJacquetZeta μ j (lt h⁻¹ Ψ) Φ s g = exp (w * Real.log ‖h.val.det‖) * LocalGodementJacquetZeta μ j Ψ Φ s (g * j h) := by
      rw [← I1]; rfl
    rw [mul_assoc, I2, ← mul_assoc, inv_mul_cancel₀ E0, one_mul]
  rw [this, pw, lg, ← Complex.exp_neg, ← Complex.exp_add, sq, qse, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, hw]
  congr 2
  push_cast
  ring

end GeneralLinearForms.Proofs₂.RecurrenceZetaShift
