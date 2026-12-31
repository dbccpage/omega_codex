import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.RootElementContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.TateIntegrals.ShellSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc (q_gt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem norm_ex (Bs : AdeleComponentProperties k) {z : v.adicCompletion k} (hz : z ≠ 0) : ∃ e : ℤ, ‖z‖ = (q v : ℝ) ^ e := by
  by_contra h
  refine hz (GeneralLinearForms.Proofs₂.TateDiagonalIntegral.sh_union v z fun hm => h ?_)
  obtain ⟨e, he⟩ := Set.mem_iUnion.1 hm
  exact ⟨-e, (GeneralLinearForms.Proofs₂.TateDiagonalIntegral.sh_norm Bs).1 he⟩

theorem ball_succ (Bs : AdeleComponentProperties k) (j : ℤ) : {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ (j + 1)} = {y | ‖y‖ ≤ (q v : ℝ) ^ j} ∪ {y | ‖y‖ = (q v : ℝ) ^ (j + 1)} := by
  have hq := q_gt v
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro h
    by_cases hz : z = 0
    · left; rw [hz, norm_zero]; positivity
    obtain ⟨e, he⟩ := norm_ex Bs hz
    rw [he] at h ⊢
    have := (zpow_le_zpow_iff_right₀ hq).1 h
    rcases this.lt_or_eq with h1 | h1
    · left; exact (zpow_le_zpow_iff_right₀ hq).2 (by omega)
    · right; rw [h1]
  · rintro (h | h)
    · exact h.trans ((zpow_le_zpow_iff_right₀ hq).2 (by omega))
    · exact h.le

theorem ball_integral_add_shell_term_eq [ProperSpace (v.adicCompletion k)] (Bs : AdeleComponentProperties k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (h0 : μ {0} = 0) (c : k) (d : ℤ)
    (gs : ∀ l : ℤ, ∫ y in {y : v.adicCompletion k | ‖y‖ = (q v : ℝ) ^ l}, conj (psi (algebraMap k _ c * ev v y⁻¹)) * ((‖y‖⁻¹ : ℝ) : ℂ) ∂μ = if d ≤ l then 1 - 1 / (q v : ℂ) else if l + 1 = d then -1 / (q v : ℂ) else 0)
    (G : v.adicCompletion k → ℂ) (hG : Continuous G) (χ E : ℂ) (hχ : χ ≠ 0) (r : ℤ) (hr : -r < d)
    (h1 : ∀ (z : v.adicCompletion k) (l : ℤ), ‖z‖ = (q v : ℝ) ^ l → -r ≤ l → G z = χ ^ l * (psi (algebraMap k _ c * ev v z⁻¹) * ((‖z‖⁻¹ : ℝ) : ℂ)) * E)
    (h2 : ∀ z : v.adicCompletion k, z ≠ 0 → ‖z‖ < (q v : ℝ) ^ (-r) → G z = 0) :
    ∀ j ≥ d, (1 - χ) * ∫ y in {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j}, G y ∂μ + χ ^ (j + 1) * (1 - 1 / (q v : ℂ)) * E = χ ^ d * (1 - 1 / ((q v : ℂ) * χ)) * E := by
  have hq := q_gt v
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < q v).ne'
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
  have gs' : ∀ l : ℤ, ∫ y in {y : v.adicCompletion k | ‖y‖ = (q v : ℝ) ^ l}, psi (algebraMap k _ c * ev v y⁻¹) * ((‖y‖⁻¹ : ℝ) : ℂ) ∂μ = if d ≤ l then 1 - 1 / (q v : ℂ) else if l + 1 = d then -1 / (q v : ℂ) else 0 := by
    intro l
    have := congrArg conj (gs l)
    rw [← integral_conj] at this
    simp only [map_mul, conj_conj, conj_ofReal, apply_ite conj, map_sub, map_div₀, map_one, map_neg, map_zero] at this
    exact this
  refine shell_sum_telescope χ (q v : ℂ) E hχ hqc d (-r - 1) (fun j => ∫ y in {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j}, G y ∂μ) (by omega) ?_ ?_
  · have hne : ∀ᵐ z ∂μ, z ≠ 0 := by rw [ae_iff]; simpa using h0
    refine integral_eq_zero_of_ae ((ae_restrict_iff' (hbm _)).2 (hne.mono fun z hz hm => h2 z hz (lt_of_le_of_lt hm ?_)))
    exact (zpow_lt_zpow_iff_right₀ hq).2 (by omega)
  · intro j hj
    show ∫ y in _, G y ∂μ = ∫ y in _, G y ∂μ + _
    rw [ball_succ Bs, setIntegral_union ?_ (hsm _) (hbi _) (hsi _)]
    · congr 1
      rw [← gs' (j + 1), ← integral_const_mul, ← integral_mul_const]
      exact setIntegral_congr_fun (hsm _) fun z hz => h1 z (j + 1) hz (by omega)
    · refine Set.disjoint_left.2 fun z (ha : ‖z‖ ≤ _) (hb' : ‖z‖ = _) => ?_
      rw [hb'] at ha
      have := (zpow_le_zpow_iff_right₀ hq).1 ha
      omega

end GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue
