import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.ConvolutionOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ} {H : Type} [Group H]

variable (n) in
def ew (s : ℂ) (x : Mx n K) : ℂ := exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)

variable (μ) in
def EmbeddedMatrixConvolution (j : GL (Fin n) K →* H) (Φ : H → ℂ) (φ : Mx n K → ℂ) (g : H) : ℂ :=
  ∫ x, ex0 (fun y => Φ (g * j y)) x * φ x ∂muM μ n n

theorem localGodementJacquetZeta_eq_embeddedMatrixConvolution (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (Φ : H → ℂ) (s : ℂ) :
    LocalGodementJacquetZeta μ j Ψ Φ s = EmbeddedMatrixConvolution μ j Φ (fun x => Ψ x * ew n s x) := by
  funext g
  unfold LocalGodementJacquetZeta EmbeddedMatrixConvolution ew ex0
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

theorem matrixConvolution_eq_embeddedMatrixConvolution (f : GL (Fin n) K → ℂ) (φ : Mx n K → ℂ) : MatrixConvolution₂ μ f φ = EmbeddedMatrixConvolution μ (MonoidHom.id _) f φ := rfl

theorem ew_mul_left_of_norm_det_eq_one (κ : GL (Fin n) K) (hdet : ‖κ.val.det‖ = 1) (s : ℂ) (x : Mx n K) :
    ew n s (κ.val * of x) = ew n s x := by
  unfold ew
  rw [show (of (κ.val * of x : Matrix (Fin n) (Fin n) K)).det = (κ.val * of x).det from rfl, Matrix.det_mul, norm_mul, hdet, one_mul]

theorem norm_ew_eq_exp (s : ℂ) (x : Mx n K) : ‖ew n s x‖ = Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖) := by
  unfold ew
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem cont_det : Continuous fun x : Mx n K => (of x).det := Continuous.matrix_det continuous_id

theorem measurable_ew (s : ℂ) : Measurable (ew n s : Mx n K → ℂ) :=
  Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    (Real.measurable_log.comp (cont_det.norm.measurable))))

theorem exists_continuous_and_norm_le_sz_pow_of_lg (j : GL (Fin n) K →* H) (Φ : H → ℂ) (h : LG j Φ) :
    ∃ r : ℕ, ∀ g, Continuous (fun x => Φ (g * j x)) ∧ ∃ B, ∀ x, ‖Φ (g * j x)‖ ≤ B * sz x ^ r := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun g => ⟨(hr g).1, ?_⟩⟩
  obtain ⟨B, hB⟩ := (hr g).2
  exact ⟨B, fun x => hB x (sz x) (one_le_sz x) (bounded_by_size x)⟩

theorem int_main (hzi : ZetaIntegrandIntegrable) (hL : Lc μ Kp Ts) (r : ℕ) : ∃ σ₀ : ℝ, ∀ (Φ : GL (Fin n) K → ℂ) (B : ℝ), Continuous Φ →
    (∀ x, ‖Φ x‖ ≤ B * sz x ^ r) → ∀ Ψ' ∈ Ts n, ∀ b : Mx n K → ℂ, Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∀ s : ℂ, σ₀ ≤ s.re - (n + 1) / 2 → Integrable (fun x => ex0 Φ x * (b x * Ψ' x * ew n s x)) (muM μ n n) := by
  obtain ⟨hmeas, σ₀, hσ⟩ := hzi K μ Kp Ts hL n r
  refine ⟨σ₀, fun Φ B hΦ hB Ψ' hΨ' b hb hb1 s hs => ?_⟩
  have hd := hL.dec n Ψ' hΨ'
  have hI := hσ (s.re - (n + 1) / 2) hs Ψ' hd.1.measurable hd.2.1
  refine (hI.norm.const_mul B).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((hmeas Φ hΦ).mul ((hb.mul hd.1.measurable).mul (measurable_ew s))).aestronglyMeasurable
  · unfold ex0
    split_ifs with h
    · have hsz : 0 ≤ sz h.unit := le_trans zero_le_one (one_le_sz _)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_ew_eq_exp, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hsz, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := hB h.unit
      have h2 := hb1 x
      have h3 := norm_nonneg (Ψ' x)
      have h4 := (Real.exp_pos ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖)).le
      have h5 := norm_nonneg (Φ h.unit)
      calc ‖Φ h.unit‖ * (‖b x‖ * ‖Ψ' x‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖))
          ≤ (B * sz h.unit ^ r) * (1 * ‖Ψ' x‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖)) := by
            apply mul_le_mul h1 _ (by positivity) (le_trans h5 h1)
            apply mul_le_mul_of_nonneg_right _ h4
            exact mul_le_mul_of_nonneg_right h2 h3
        _ = B * (sz h.unit ^ r * ‖Ψ' x‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖)) := by ring
    · simp

end

end GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
