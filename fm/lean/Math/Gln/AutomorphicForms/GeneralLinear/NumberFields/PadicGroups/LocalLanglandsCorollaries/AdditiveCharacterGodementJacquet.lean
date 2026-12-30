import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.AdditiveCharacterMeasures

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical NNReal

noncomputable section
namespace GeneralLinearForms.LocalBijection.CharacterLc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n : ℕ} {μ : Measure (kv v)} {ψ : AddChar (kv v) ℂ} {δ c : (kv v)ˣ} {r : ℝ≥0}
  {β β' : Multiset ℂ} {Φ : Mx n (kv v) → ℂ} {f : GLv v n → ℂ} {F : ℂ → ℂ}

omit [AdeleTopologyProperties K] in
theorem mono_const {a : ℂ} (h : a ≠ 0) : Mono v fun _ => a := ⟨a, h, 0, by simp⟩
theorem zeta_smul [SigmaFinite μ] (r0 : r ≠ 0) (h : IsZeta μ β Φ f F) : IsZeta (r • μ) β Φ f ((fun _ => ((r : ℝ) : ℂ) ^ (n * n)) * F) := by
  refine ⟨(mono_const (by simp [r0])).mul_mem h.1, h.2.mono fun s k => ?_⟩
  rw [matrixMeasure_smul, integral_smul_nnreal_measure, Pi.mul_apply, k.2]
  exact ⟨k.1.smul_measure_nnreal, by simp [NNReal.smul_def]; ring⟩
theorem quotients_smul [SigmaFinite μ] (r0 : r ≠ 0) {C : Set (GLv v n → ℂ)} (h : quotients μ β C = laurent v) : quotients (r • μ) β C = laurent v :=
  (mono_const (a := ((r : ℝ) : ℂ) ^ (n * n)) (by simp [r0])).span h (fun _ ⟨_, _, _, _, k⟩ => k.1) fun _ ⟨_, a, _, b, k⟩ => ⟨_, a, _, b, zeta_smul r0 k⟩
omit [AdeleTopologyProperties K] in
theorem fourier_smul [SigmaFinite μ] (y) : fourier (r • μ) (ψ.mulShift c.val) Φ y = ((r : ℝ) : ℂ) ^ (n * n) * fourier μ ψ Φ (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)) y) := by
  have e : of (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)) y) = c.val • of y := by
    rw [scalarUnit_eq_diagonal_const, smul_eq_diagonal_mul]; rfl
  rw [fourier, fourier, matrixMeasure_smul, integral_smul_nnreal_measure, e]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, AddChar.mulShift_apply, NNReal.smul_def, real_smul, NNReal.coe_pow, ofReal_pow]
omit [AdeleTopologyProperties K] in
theorem det_scalarMatrix₃ : (of (WeightedShifting.mx (blockScalarDiagonal n c : GLv v n))).det = c.val ^ n := by
  rw [scalarUnit_eq_diagonal_const]; show (diagonal _).det = _; simp
theorem zeta_centre (H : WeightedShifting.IsSelfDual μ ψ δ) {w a : ℂ} (w0 : w ≠ 0) (a0 : a ≠ 0) (hw : ∀ g, f g = w * f (blockScalarDiagonal n c * g)) (h : IsZeta μ β Φ f F) :
    IsZeta μ β (fun y => a * Φ (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)) y)) f ((fun s => (a * w * (‖c.val ^ n‖⁻¹ ^ n : ℝ)) * exp ((s - (n + 1) / 2) * Real.log ‖(c⁻¹ ^ n).val‖)) * F) := by
  have c0 : c.val ^ n ≠ 0 := pow_ne_zero _ c.ne_zero
  refine ⟨(mono_abs (mul_ne_zero (mul_ne_zero a0 w0) (by simp)) _ _).mul_mem h.1, h.2.mono fun s k => ?_⟩
  have e : integrand (fun y => a * Φ (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)) y)) f s = fun y => (a * w * exp ((s - (n + 1) / 2) * Real.log ‖(c⁻¹ ^ n).val‖)) * integrand Φ f s (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)) y) := by
    funext y
    have d : (of (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)) y)).det = c.val ^ n * (of y).det := by rw [← det_scalarMatrix₃, ← det_mul]; rfl
    rcases WeightedShifting.det_eq_zero_or_exists_mx y with y0 | ⟨g, rfl⟩
    · have e1 : ex0 f y = 0 := WeightedShifting.extend_zero f y0
      have e2 : ex0 f (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)) y) = 0 := WeightedShifting.extend_zero f (by rw [d, y0, mul_zero])
      simp only [integrand, e1, e2, zero_mul, mul_zero]
    · have e1 : ex0 f (WeightedShifting.mx g) = w * f (blockScalarDiagonal n c * g) := (WeightedShifting.extend_toMatrix f g).trans (hw g)
      have e2 : ex0 f (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)) (WeightedShifting.mx g)) = f (blockScalarDiagonal n c * g) := by rw [← WeightedShifting.toMatrix_mul_eq_mul]; exact WeightedShifting.extend_toMatrix f _
      have e3 : Real.log ‖(of (WeightedShifting.mx g)).det‖ = Real.log ‖(c⁻¹ ^ n).val‖ + Real.log ‖(of (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)) (WeightedShifting.mx g))).det‖ := by
        rw [d, norm_mul, Real.log_mul (norm_ne_zero_iff.2 c0) (norm_ne_zero_iff.2 (WeightedShifting.det_mx_ne_zero g))]; simp
      simp only [integrand, e1, e2]
      rw [e3, ofReal_add, mul_add, exp_add]; ring
  have M : (muM μ n n).map (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c))) = ENNReal.ofReal (‖c.val ^ n‖⁻¹ ^ n) • muM μ n n := det_scalarMatrix₃ (n := n) (c := c) ▸ WeightedShifting.MatrixNormsChangeOfVariables.left_map H _ (WeightedShifting.det_mx_ne_zero _)
  have me : AEMeasurable (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c : GLv v n))) (muM μ n n) := (WeightedShifting.continuous_mul continuous_const continuous_id).measurable.aemeasurable
  have I : Integrable (integrand Φ f s) ((muM μ n n).map (WeightedShifting.mul (WeightedShifting.mx (blockScalarDiagonal n c)))) := M ▸ k.1.smul_measure ENNReal.ofReal_ne_top
  rw [e]
  refine ⟨(I.comp_aemeasurable me).const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_map me I.aestronglyMeasurable, M, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Pi.mul_apply, k.2, real_smul]
  ring

theorem standard (H : WeightedShifting.IsSelfDual μ ψ δ) (hr : (r : ℝ) = √‖c.val‖) (π : Irr v n) {P} (h : π.StandardFactors μ ψ β β' P) :
    π.StandardFactors (r • μ) (ψ.mulShift c.val) β β' fun s => π.central c * absPow (n * (s - 1 / 2)) c * P s := by
  have := H.haar
  have c0 := norm_pos_iff.2 c.ne_zero
  have r0 : r ≠ 0 := fun e => (Real.sqrt_pos.2 c0).ne (by rw [← hr, e]; rfl)
  refine ⟨fun Φ hΦ f hf => ?_, quotients_smul r0 h.2.1, quotients_smul r0 h.2.2⟩
  obtain ⟨F, F', a, b, e⟩ := h.1 Φ hΦ f hf
  obtain ⟨x, l, -, rfl⟩ := hf
  rw [funext (fourier_smul (μ := μ) (Φ := Φ))]
  refine ⟨_, _, zeta_smul r0 a, zeta_smul r0 (zeta_centre (c := c) H (π.central_ne_zero c) (by simp [r0]) (fun g => ?_) b), fun s => ?_⟩
  · rw [← smul_eq_mul, ← map_smul, ← π.scalarMatrix_action_eq_central_smul, ← Module.End.mul_apply, ← map_mul, scalarUnit_commute c g, _root_.mul_inv_rev, mul_inv_cancel_left]
  · obtain ⟨y, hy⟩ : ∃ y : ℝ, ‖c.val‖ = Real.exp y := ⟨_, (Real.exp_log c0).symm⟩
    have k : ((r : ℝ) : ℂ) ^ (n * n) * (‖c.val ^ n‖⁻¹ ^ n : ℝ) * exp ((1 - s - (n + 1) / 2) * Real.log ‖(c⁻¹ ^ n).val‖) = absPow (n * (s - 1 / 2)) c := by
      simp only [absPow, hr, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, norm_pow, norm_inv, hy, ← Real.exp_half, ← Real.exp_nat_mul, ← Real.exp_neg, Real.log_exp, ofReal_exp,
        ← exp_nat_mul, ← exp_add]
      congr 1
      push_cast; ring
    simp only [Pi.mul_apply, e, ← k]
    ring

end GeneralLinearForms.LocalBijection.CharacterLc
