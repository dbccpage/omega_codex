import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.IwasawaIntegral.FiniteMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂ GeneralLinearForms.Proofs₂.ClassAdmissibilityAction

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

noncomputable def LocalZetaIntegrand₃ (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (w : ℂ) (x : Mx n (v.adicCompletion k)) : ℂ :=
  ex0 Λ x * Ψ x * exp (w * Real.log ‖(of x).det‖)

theorem zetaIntegral_eq_integral_localZetaIntegrand (μ : Measure (v.adicCompletion k)) (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (s : ℂ) :
    LocalGodementJacquetZeta μ (MonoidHom.id _) Ψ Λ s 1 = ∫ x, LocalZetaIntegrand₃ Λ Ψ (s - (n + 1) / 2) x ∂muM μ n n := by
  unfold LocalGodementJacquetZeta LocalZetaIntegrand₃ ex0
  simp

theorem extendByZero_mul_right₃ (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (κ : GL (Fin n) (v.adicCompletion k)) (x : Mx n (v.adicCompletion k)) : ex0 Λ (of.symm (of x * κ.val)) = ex0 (fun g => Λ (g * κ)) x := by
  unfold ex0
  by_cases hx : IsUnit (of x)
  · have hx' : IsUnit (of (of.symm (of x * κ.val))) := hx.mul κ.isUnit
    rw [dif_pos hx, dif_pos hx']
    have eu : hx'.unit = hx.unit * κ := Units.ext rfl
    rw [eu]
  · have hx' : ¬ IsUnit (of (of.symm (of x * κ.val))) := fun hh => hx (by
      have := hh.mul κ⁻¹.isUnit
      have e' : of (of.symm (of x * κ.val)) * κ⁻¹.val = of x := by
        show of x * κ.val * κ⁻¹.val = of x
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rwa [e'] at this)
    rw [dif_neg hx, dif_neg hx']

theorem norm_det_of_mem_integralGL (Bs : AdeleComponentProperties k) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) : ‖κ.val.det‖ = 1 := by
  have := ((Bs.nrm v κ.val.det).2.1 0).1 (by simpa using valuation_det_eq_one_of_mem_integralGL hκ)
  simpa using this

theorem norm_det_mul_integralGL (Bs : AdeleComponentProperties k) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (x : Mx n (v.adicCompletion k)) : ‖(of (of.symm (of x * κ.val))).det‖ = ‖(of x).det‖ := by
  have d : (of (of.symm (of x * κ.val))).det = (of x).det * κ.val.det := Matrix.det_mul _ _
  rw [d, norm_mul, norm_det_of_mem_integralGL Bs hκ, mul_one]

theorem Gz_mul_right_of_mem_Kl (Bs : AdeleComponentProperties k) {t' : v.adicCompletion k} {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} (hL : HasLevelAlong v (MonoidHom.id _) t' Λ) {Ψ : Mx n (v.adicCompletion k) → ℂ}
    (hΨ : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t', ∀ x, Ψ (of.symm (of x * κ.val)) = Ψ x) (w : ℂ) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t') (x : Mx n (v.adicCompletion k)) :
    LocalZetaIntegrand₃ Λ Ψ w (of.symm (of x * κ.val)) = LocalZetaIntegrand₃ Λ Ψ w x := by
  unfold LocalZetaIntegrand₃
  rw [extendByZero_mul_right₃, hΨ κ hκ, norm_det_mul_integralGL Bs hκ.1]
  have : (fun g => Λ (g * κ)) = Λ := funext fun g => hL κ hκ g
  rw [this]

theorem continuous_det_adic : Continuous fun x : Mx n (v.adicCompletion k) => (of x).det :=
  Continuous.matrix_det (continuous_id : Continuous fun x : Matrix (Fin n) (Fin n) (v.adicCompletion k) => x)

theorem measurable_zetaIntegrand [ProperSpace (v.adicCompletion k)] (zi1 : ∀ f : GL (Fin n) (v.adicCompletion k) → ℂ, Continuous f → Measurable (ex0 f)) {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} (cΛ : Continuous Λ) {Ψ : Mx n (v.adicCompletion k) → ℂ}
    (cΨ : Continuous Ψ) (w : ℂ) : Measurable (LocalZetaIntegrand₃ Λ Ψ w) := by
  refine ((zi1 Λ cΛ).mul cΨ.measurable).mul ?_
  exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (Real.measurable_log.comp (continuous_norm.comp continuous_det_adic).measurable)))

theorem exists_bound_zetaIntegrand {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} {C : ℝ} (hC : ∀ g, ‖Λ g‖ ≤ C) {Ψ : Mx n (v.adicCompletion k) → ℂ} (cΨ : Continuous Ψ) (hs : HasCompactSupport Ψ) {w : ℂ} (hw : 0 ≤ w.re) :
    ∃ B, ∀ x, ‖LocalZetaIntegrand₃ Λ Ψ w x‖ ≤ B := by
  have c0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  obtain ⟨B1, hB1⟩ := hs.exists_bound_of_continuous cΨ
  obtain ⟨D, hD⟩ := (show IsCompact (tsupport Ψ) from hs).exists_bound_of_continuousOn (f := fun x : Mx n (v.adicCompletion k) => (of x).det) continuous_det_adic.continuousOn
  have b0 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  refine ⟨C * B1 * Real.exp (w.re * Real.log (max 1 D)), fun x => ?_⟩
  unfold LocalZetaIntegrand₃
  by_cases hx : x ∈ tsupport Ψ
  · rw [norm_mul, norm_mul, Complex.norm_exp]
    have h1 : ‖ex0 Λ x‖ ≤ C := by
      unfold ex0; split_ifs
      · exact hC _
      · simpa using c0
    have h3 : (w * (Real.log ‖(of x).det‖ : ℂ)).re ≤ w.re * Real.log (max 1 D) := by
      rw [Complex.re_mul_ofReal]
      refine mul_le_mul_of_nonneg_left ?_ hw
      by_cases d0 : ‖(of x).det‖ = 0
      · rw [d0, Real.log_zero]; exact Real.log_nonneg (le_max_left _ _)
      · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm d0)) ((hD x hx).trans (le_max_right _ _))
    exact mul_le_mul (mul_le_mul h1 (hB1 x) (norm_nonneg _) c0) (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (mul_nonneg c0 b0)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp only [mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg c0 b0) (Real.exp_pos _).le

end GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
