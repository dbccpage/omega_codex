import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SquareIntegrals.LastRowBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftSquareIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {r : ℕ}

theorem dd1 : dd ℝ = 1 := by simp [dd]
theorem modulus_real_eq_norm (x : ℝ) : md x = ‖x‖ := by rw [md, dd1, pow_one]

theorem rt_cons_succ (T : Fin r → ℝˣ) (i : Fin r) : rt (Fin.cons 1 T : Fin (r + 1) → ℝˣ) i.succ = rt T i := by
  unfold rt
  rw [Fin.cons_succ]
  by_cases h : i.val + 1 < r
  · rw [dif_pos h, dif_pos (by simp; omega)]
    rfl
  · rw [dif_neg h, dif_neg (by simp; omega)]

theorem prodL (T : Fin r → ℝˣ) (N : ℕ) :
    ∏ i : Fin (r + 1), (if i.val + 1 < r + 1 then (1 + ‖(rt (Fin.cons 1 T : Fin (r + 1) → ℝˣ) i).val‖) ^ N else 1) =
      (∏ i : Fin r, (1 + if i.val = 0 then ‖(T i).val‖⁻¹ else 0) * (1 + if i.val + 1 < r then ‖(rt T i).val‖ else 0)) ^ N := by
  rw [Fin.prod_univ_succ, prod_mul_distrib, mul_pow, ← prod_pow _ _ (fun i : Fin r => (1 + if i.val + 1 < r then ‖(rt T i).val‖ else 0))]
  congr 1
  · cases r with
    | zero => simp
    | succ k =>
      rw [Fin.prod_univ_succ]
      have e : rt (Fin.cons 1 T : Fin (k + 1 + 1) → ℝˣ) 0 = (T 0)⁻¹ := by
        unfold rt
        rw [dif_pos (by simp)]
        show 1 * ((Fin.cons 1 T : Fin (k + 1 + 1) → ℝˣ) (Fin.succ 0))⁻¹ = _
        rw [Fin.cons_succ, one_mul]
      simp [e]
  · refine prod_congr rfl fun i _ => ?_
    rw [rt_cons_succ]
    by_cases h : i.val + 1 < r
    · simp [h]
    · simp [h]

theorem prod_modulus_cons_rpow (T : Fin r → ℝˣ) (e : ℕ → ℝ) :
    ∏ i : Fin (r + 1), md ((Fin.cons 1 T : Fin (r + 1) → ℝˣ) i).val ^ (e i.val + (((r + 1 : ℕ) : ℝ) - 1) / 2 - i.val) =
      ∏ i : Fin r, ‖(T i).val‖ ^ (e (i.val + 1) + (r : ℝ) / 2 - i.val - 1) := by
  rw [Fin.prod_univ_succ]
  have : md ((Fin.cons 1 T : Fin (r + 1) → ℝˣ) 0).val = 1 := by simp [modulus_real_eq_norm]
  rw [this, Real.one_rpow, one_mul]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.cons_succ, modulus_real_eq_norm]
  congr 1
  simp only [Fin.val_succ]
  push_cast; ring

theorem iwasawaIntegrand_units (Φ : GL (Fin r) ℝ → ℂ) (o : GL (Fin r) ℝ) (T : Fin r → ℝˣ) :
    inI Φ o (fun i => (T i).val) = Φ (dg T * o) * ∏ i : Fin r, mp (T i).val (2 * i.val - r) := by
  unfold inI
  rw [dif_pos (fun i => (T i).ne_zero)]
  simp

theorem norm_left_integrand_eq (μ : Measure ℝ) (W : GL (Fin (r + 1)) ℝ → ℂ) (W' : GL (Fin r) ℝ → ℂ) (s : ℂ) (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) (T : Fin r → ℝˣ) :
    ‖inI (archDualZetaIntegrand μ W W' s) o (fun i => (T i).val)‖ = ‖W (sg (r + 1) ^ r * hY (dg T * o) 0)‖ * ‖W' (dg T * o)‖ * ∏ i : Fin r, ‖(T i).val‖ ^ (s.re - 1 / 2 + 2 * i.val - r) := by
  rw [iwasawaIntegrand_units, archDualZetaIntegrand, integral_matrixMeasure_of_eq_zero μ r _ (by omega), mul_assoc, norm_mul, norm_mul, LeftMajorant.nrm_prod T o ho]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [dd1, pow_one]
  congr 1
  simp
  ring

theorem xform (W' : GL (Fin r) ℝ → ℂ) (ε : ℝ) (A : ℕ) (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) (T : Fin r → ℝˣ) :
    ‖inI (fun x => ((‖W' x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ (wl r * transposeInverse₃ x)‖) ^ A : ℝ) : ℂ) * mp (wl r * transposeInverse₃ x).val.det (1 - ε)) o (fun i => (T i).val)‖ =
      ‖W' (dg T * o)‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ (wl r * transposeInverse₃ (dg T * o))‖) ^ A * ∏ i : Fin r, ‖(T i).val‖ ^ (-(1 - ε) + 2 * i.val - r) := by
  have hu : ∀ i, 0 < ‖(T i).val‖ := fun i => norm_pos_iff.2 (T i).ne_zero
  have hd : ‖(dg T * o).val.det‖ = ∏ i, ‖(T i).val‖ := by
    rw [Units.val_mul, det_mul, norm_mul, LeftMajorant.norm_det_eq_one_of_unitary o ho, mul_one]
    simp [dg, det_diagonal]
  have hP : 0 < ∏ i, ‖(T i).val‖ := prod_pos fun i _ => hu i
  have hne : (wl r * transposeInverse₃ (dg T * o)).val.det ≠ 0 := by
    rw [← norm_pos_iff, det_wt, hd]; positivity
  rw [iwasawaIntegrand_units, mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, LeftMajorant.mp_nrm hne, det_wt, hd, dd1, pow_one, norm_prod]
  congr 1
  rw [Real.inv_rpow hP.le, ← Real.rpow_neg hP.le, ← Real.finsetProd_rpow _ _ (fun i _ => (hu i).le), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [LeftMajorant.mp_nrm (T i).ne_zero, dd1, pow_one, ← Real.rpow_add (hu i)]
  congr 1
  simp
  ring

end GeneralLinearForms.Proofs₂.LeftSquareIntegral
