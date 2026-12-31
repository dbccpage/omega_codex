import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.NearUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section

namespace GeneralLinearForms.Proofs₂.L_j35
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] {n : ℕ}

def uf (y : Mx n K) : GL (Fin n) K := if h : IsUnit (of y) then h.unit else 1

lemma continuousAt_toUnit (y : Mx n K) (hy : IsUnit (of y)) : ContinuousAt uf y := by
  rw [ContinuousAt, Filter.tendsto_def]
  intro O hO
  obtain ⟨O', hO'O, hO', hyO'⟩ := mem_nhds_iff.1 hO
  have h1 : hy.unit ∈ O' := by
    unfold uf at hyO'
    rwa [dif_pos hy] at hyO'
  filter_upwards [GeneralLinearForms.GodementJacquet.InvertibleMatrixNeighbourhood.near_unit y hy O' hO' h1] with y' ⟨h', h''⟩
  apply hO'O
  show uf y' ∈ O'
  unfold uf
  rw [dif_pos h']
  exact h''

lemma unit_open : IsOpen {y : Mx n K | IsUnit (of y)} := by
  have e : {y : Mx n K | IsUnit (of y)} = {y : Mx n K | (of y).det ≠ 0} := by
    ext y
    simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [e]
  exact isOpen_ne_fun (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) K => y.det) continuous_const

lemma sz_pos (x : GL (Fin n) K) : 0 < sz x := by
  unfold sz
  have : 0 ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := by positivity
  linarith

end

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
  {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

lemma measurable_extendByZero_prod (F : X × GL (Fin n) K → ℂ) (hF : Continuous F) :
    Measurable (fun p : X × Mx n K => ex0 (fun x => F (p.1, x)) p.2) := by
  have e : (fun p : X × Mx n K => ex0 (fun x => F (p.1, x)) p.2) =
      {p : X × Mx n K | IsUnit (of p.2)}.piecewise (fun p => F (p.1, uf p.2)) 0 := by
    funext p
    unfold ex0 uf
    by_cases h : IsUnit (of p.2)
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h]
  rw [e]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const ?_
  · intro p hp
    exact (hF.continuousAt.comp (continuousAt_fst.prodMk ((continuousAt_toUnit p.2 hp).comp continuousAt_snd))).continuousWithinAt
  · exact (unit_open.preimage continuous_snd).measurableSet

end

theorem integrable_zetaIntegrand_prod (hzi : ZetaIntegrandIntegrable) {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    (Kp : ∀ n, Subgroup (GL (Fin n) K)) (Ts : ∀ n, Set (Mx n K → ℂ)) (hL : Lc μ Kp Ts) (n r : ℕ) :
    ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → ∀ Ψ ∈ Ts n, ∀ {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsFiniteMeasure m] (F : X × GL (Fin n) K → ℂ) (C : ℝ),
      Continuous F → (∀ᵐ a ∂m, ∀ x, ‖F (a, x)‖ ≤ C * sz x ^ r) →
      Integrable (fun p : X × Mx n K => ex0 (fun x => F (p.1, x)) p.2 * Ψ p.2 * exp (s * Real.log ‖(of p.2).det‖))
        (m.prod (muM μ n n)) := by
  obtain ⟨-, σ₀, hσ⟩ := hzi K μ Kp Ts hL n r
  refine ⟨σ₀, fun s hs Ψ hΨ X _ _ _ _ m _ F C hF hb => ?_⟩
  obtain ⟨hΨc, hΨd, -⟩ := hL.dec n Ψ hΨ
  have hI := hσ s.re hs Ψ hΨc.measurable hΨd
  have := hL.haar
  have : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  have hdet : Continuous (fun y : Mx n K => (of y).det) :=
    (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) K => y.det)
  refine Integrable.mono' ((hI.norm.const_mul C).comp_snd m) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine ((measurable_extendByZero_prod F hF).mul (hΨc.measurable.comp measurable_snd)).mul ?_
    exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (Real.measurable_log.comp (continuous_norm.measurable.comp (hdet.measurable.comp measurable_snd)))))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with p hp
    unfold ex0
    by_cases h : IsUnit (of p.2)
    · simp only [dif_pos h]
      have hre : (s * (Real.log ‖(of p.2).det‖ : ℂ)).re = s.re * Real.log ‖(of p.2).det‖ := by simp
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp, hre, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sz_pos _), abs_of_pos (Real.exp_pos _)]
      calc ‖F (p.1, h.unit)‖ * ‖Ψ p.2‖ * Real.exp (s.re * Real.log ‖(of p.2).det‖)
          ≤ (C * sz h.unit ^ r) * ‖Ψ p.2‖ * Real.exp (s.re * Real.log ‖(of p.2).det‖) := by
            gcongr
            exact hp _
        _ = C * (sz h.unit ^ r * ‖Ψ p.2‖ * Real.exp (s.re * Real.log ‖(of p.2).det‖)) := by ring
    · simp [dif_neg h]

end GeneralLinearForms.Proofs₂.L_j35
