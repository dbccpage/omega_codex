import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.RootElementMembership

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc (q_gt)
open GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue (ball_succ val_simpleRootElement simpleRootElement_mul_simpleRootElement)

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem ex_nrm (Bs : AdeleComponentProperties k) (v : Pl k) (j : ℤ) : ∃ a : v.adicCompletion k, a ≠ 0 ∧ ‖a‖ = (q v : ℝ) ^ j := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have h1 : ‖ϖ.val‖ = (q v : ℝ) ^ (-1 : ℤ) := ((Bs.nrm v ϖ.val).2.1 1).1 hϖ
  have hq := q_gt v
  refine ⟨ϖ.val ^ (-j), zpow_ne_zero _ ϖ.ne_zero, ?_⟩
  rw [norm_zpow, h1, ← _root_.zpow_mul]; congr 1; ring

theorem vol (lcF : GodementJacquet.AdicCompletionProperMeasure) (Bs : AdeleComponentProperties k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (h1 : M1 v μ) (j : ℤ) :
    μ {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j} = ENNReal.ofReal ((q v : ℝ) ^ j) := by
  obtain ⟨a, a0, ha⟩ := ex_nrm Bs v (-j)
  have hq := q_gt v
  have hm := ((lcF k v).2.2 μ inferInstance).2.1 a a0
  have hs : MeasurableSet {y : v.adicCompletion k | ‖y‖ ≤ 1} := (isClosed_le continuous_norm continuous_const).measurableSet
  have h2 := congrArg (fun ν : Measure (v.adicCompletion k) => ν {y | ‖y‖ ≤ 1}) hm
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  rw [Measure.map_apply (continuous_const_mul a).measurable hs, h1, mul_one, ha, _root_.zpow_neg, inv_inv] at h2
  rw [← h2]; congr 1; ext y
  have hp : (0 : ℝ) < (q v : ℝ) ^ j := by positivity
  simp only [Set.mem_setOf_eq, Set.mem_preimage, norm_mul, ha, _root_.zpow_neg]
  rw [inv_mul_le_iff₀ hp, mul_one]

theorem stab [ProperSpace (v.adicCompletion k)] (Bs : AdeleComponentProperties k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    (hv : ∀ j : ℤ, μ {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j} = ENNReal.ofReal ((q v : ℝ) ^ j))
    (G : v.adicCompletion k → ℂ) (hG : Continuous G) (χ E : ℂ) (hχ : χ ≠ 0) (j₀ : ℤ)
    (h1 : ∀ (z : v.adicCompletion k) (l : ℤ), ‖z‖ = (q v : ℝ) ^ l → j₀ < l → G z = χ ^ l * ((‖z‖⁻¹ : ℝ) : ℂ) * E) :
    ∀ j ≥ j₀, (1 - χ) * ∫ y in {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j}, G y ∂μ + χ ^ (j + 1) * (1 - 1 / (q v : ℂ)) * E
      = (1 - χ) * ∫ y in {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j₀}, G y ∂μ + χ ^ (j₀ + 1) * (1 - 1 / (q v : ℂ)) * E := by
  have hq := q_gt v
  have hq0 : (0 : ℝ) < q v := by linarith
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hb : ∀ j : ℤ, {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j} = Metric.closedBall 0 ((q v : ℝ) ^ j) := fun j => by
    ext z; simp
  have hbm : ∀ j : ℤ, MeasurableSet {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j} := fun j => by
    rw [hb]; exact Metric.isClosed_closedBall.measurableSet
  have hsm : ∀ j : ℤ, MeasurableSet {y : v.adicCompletion k | ‖y‖ = (q v : ℝ) ^ j} := fun j =>
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have hbi : ∀ j : ℤ, IntegrableOn G {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j} μ := fun j => by
    rw [hb]; exact hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hsi : ∀ j : ℤ, IntegrableOn G {y : v.adicCompletion k | ‖y‖ = (q v : ℝ) ^ j} μ := fun j =>
    (hbi j).mono_set fun z (hz : ‖z‖ = _) => hz.le
  have hdj : ∀ j : ℤ, Disjoint {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j} {y | ‖y‖ = (q v : ℝ) ^ (j + 1)} := fun j => by
    refine Set.disjoint_left.2 fun z (ha : ‖z‖ ≤ _) (hb' : ‖z‖ = _) => ?_
    rw [hb'] at ha
    have := (zpow_le_zpow_iff_right₀ hq).1 ha
    omega
  have hr : ∀ j : ℤ, μ.real {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j} = (q v : ℝ) ^ j := fun j => by
    rw [Measure.real, hv, ENNReal.toReal_ofReal (by positivity)]
  have hsh : ∀ j : ℤ, μ.real {y : v.adicCompletion k | ‖y‖ = (q v : ℝ) ^ (j + 1)} = (q v : ℝ) ^ (j + 1) - (q v : ℝ) ^ j := fun j => by
    have hf : μ {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ (j + 1)} ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
    have h := hr (j + 1)
    rw [ball_succ Bs, measureReal_union (hdj j) (hsm _) (by rw [hv]; exact ENNReal.ofReal_ne_top)
      (ne_top_of_le_ne_top hf (measure_mono fun z (hz : ‖z‖ = _) => hz.le)), hr] at h
    linarith
  intro j hj
  induction j, hj using Int.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih, ball_succ Bs, setIntegral_union (hdj j) (hsm _) (hbi _) (hsi _)]
    have e1 : ∫ y in {y : v.adicCompletion k | ‖y‖ = (q v : ℝ) ^ (j + 1)}, G y ∂μ = χ ^ (j + 1) * (1 - 1 / (q v : ℂ)) * E := by
      rw [setIntegral_congr_fun (g := fun _ => χ ^ (j + 1) * ((((q v : ℝ) ^ (j + 1))⁻¹ : ℝ) : ℂ) * E) (hsm _)
        (fun z (hz : ‖z‖ = _) => by simp only []; rw [h1 z (j + 1) hz (by omega), hz]), setIntegral_const, hsh]
      simp only [Complex.real_smul]
      push_cast
      rw [zpow_add_one₀ hqc]
      have : (q v : ℂ) ^ j ≠ 0 := zpow_ne_zero _ hqc
      field_simp
    rw [e1, zpow_add_one₀ hχ (j + 1)]
    ring

end GeneralLinearForms.Proofs₂.LocalIntertwiningExistence
