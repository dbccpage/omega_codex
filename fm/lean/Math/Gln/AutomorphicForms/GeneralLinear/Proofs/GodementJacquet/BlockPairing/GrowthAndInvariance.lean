import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.IntegrandBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n i l : ℕ}

theorem isFiniteMeasure_bandMeasure (hB : ∀ a b : ℝ, qm k i i {g | lnd g ∈ Set.Icc a b} < ⊤) (w : ℝ) : IsFiniteMeasure (mb k i w) := by
  unfold mb
  refine isFiniteMeasure_restrict.2 (ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (hB 0 w)))
  exact fun g hg => ⟨hg.1, hg.2.le⟩

theorem ae_bandMeasure_of_forall (hl : IdeleLogNormProperties k) (w : ℝ) {p : G k i → Prop} (h : ∀ a, lnd a ∈ Set.Icc 0 w → p a) : ∀ᵐ a ∂mb k i w, p a :=
  ae_restrict_of_forall_mem (measurableSet_logNormDet_mem hl _ measurableSet_Ico) fun a ha => h a ⟨ha.1, ha.2.le⟩

theorem aestronglyMeasurable_blockPairingIntegrand (hl : IdeleLogNormProperties k) (y : ℝ) {e : G k i → ℂ} {Θ : G k (i + l) → ℂ} (he : Continuous e) (hΘ : Continuous Θ) (d : G k l)
    (μ : Measure (G k i)) : AEStronglyMeasurable (dnI y e Θ d) μ :=
  ((continuous_blockPairingIntegrand hl y he hΘ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

theorem integ (hl : IdeleLogNormProperties k) (hB : ∀ a b : ℝ, qm k i i {g | lnd g ∈ Set.Icc a b} < ⊤) (w y : ℝ) {e : G k i → ℂ} {Θ : G k (i + l) → ℂ}
    (he : Continuous e) (hΘ : Continuous Θ) {r : ℕ} {C : ℝ} (hC : ∀ d a, lnd a ∈ Set.Icc 0 w → ‖dnI y e Θ d a‖ ≤ C * hh d ^ r) (d : G k l) :
    Integrable (dnI y e Θ d) (mb k i w) :=
  haveI := isFiniteMeasure_bandMeasure hB w
  Integrable.of_bound (aestronglyMeasurable_blockPairingIntegrand hl y he hΘ d _) (C * hh d ^ r) (ae_bandMeasure_of_forall hl w (hC d))

theorem cont_dn (hl : IdeleLogNormProperties k) (hh2 : AdelicHeightRules k l) (hB : ∀ a b : ℝ, qm k i i {g | lnd g ∈ Set.Icc a b} < ⊤) (w y : ℝ) {e : G k i → ℂ}
    {Θ : G k (i + l) → ℂ} (he : Continuous e) (hΘ : Continuous Θ) {r : ℕ} {C : ℝ} (h0 : 0 ≤ C)
    (hC : ∀ d a, lnd a ∈ Set.Icc 0 w → ‖dnI y e Θ d a‖ ≤ C * hh d ^ r) : Continuous (dn w y e Θ) := by
  have := isFiniteMeasure_bandMeasure hB w
  unfold dn
  refine Continuous.mul ?_ (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp (continuous_logNormDet₄ hl))))
  refine continuous_iff_continuousAt.2 fun d0 => ?_
  refine continuousAt_of_dominated (bound := fun _ => C * (hh d0 + 1) ^ r) (Eventually.of_forall fun d => aestronglyMeasurable_blockPairingIntegrand hl y he hΘ d _) ?_
    (integrable_const _) (Eventually.of_forall fun a => ?_)
  · filter_upwards [hh2.cont.continuousAt.eventually_lt continuousAt_const (lt_add_one (hh d0))] with d hd
    refine ae_bandMeasure_of_forall hl w fun a ha => (hC d a ha).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (hh2.one _).1) hd.le r) h0
  · exact ((continuous_blockPairingIntegrand hl y he hΘ).comp (continuous_id.prodMk continuous_const)).continuousAt

theorem exp_le (hh2 : AdelicHeightRules k l) (c0 : ℕ) (h : ∀ g : G k l, |lnd g| ≤ c0 * (1 + Real.log (hh g))) (d : G k l) :
    ‖exp ((i : ℂ) / 2 * (lnd d : ℂ))‖ ≤ Real.exp (i * c0) * hh d ^ (i * c0) := by
  have p : 1 ≤ hh d := (hh2.one d).1
  have q : 0 ≤ Real.log (hh d) := Real.log_nonneg p
  have e1 : Real.exp (i * c0) * hh d ^ (i * c0) = Real.exp (i * c0 + ((i * c0 : ℕ) : ℝ) * Real.log (hh d)) := by
    rw [Real.exp_add, Real.exp_nat_mul (Real.log (hh d)), Real.exp_log (lt_of_lt_of_le one_pos p)]
  rw [e1, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have e2 : ((i : ℂ) / 2 * (lnd d : ℂ)).re = (i : ℝ) / 2 * lnd d := by simp
  rw [e2]; push_cast
  have h1 := (le_abs_self _).trans (h d)
  have h2 : (0 : ℝ) ≤ c0 * (1 + Real.log (hh d)) := by positivity
  have h3 : (i : ℝ) / 2 * lnd d ≤ (i : ℝ) / 2 * (c0 * (1 + Real.log (hh d))) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (0 : ℝ) ≤ (i : ℝ) / 2 * (c0 * (1 + Real.log (hh d))) := by positivity
  nlinarith

theorem grow (hl : IdeleLogNormProperties k) (hh2 : AdelicHeightRules k l) (hB : ∀ a b : ℝ, qm k i i {g | lnd g ∈ Set.Icc a b} < ⊤) (w y : ℝ) {e : G k i → ℂ}
    {Θ : G k (i + l) → ℂ} {r : ℕ} {C : ℝ} (h0 : 0 ≤ C) (hC : ∀ d a, lnd a ∈ Set.Icc 0 w → ‖dnI y e Θ d a‖ ≤ C * hh d ^ r)
    (c0 : ℕ) (h : ∀ g : G k l, |lnd g| ≤ c0 * (1 + Real.log (hh g))) :
    ∃ C', ∀ d, ‖dn w y e Θ d‖ ≤ C' * hh d ^ (r + i * c0) := by
  have := isFiniteMeasure_bandMeasure hB w
  refine ⟨C * (mb k i w).real Set.univ * Real.exp (i * c0), fun d => ?_⟩
  have p : 0 ≤ hh d := le_trans zero_le_one (hh2.one d).1
  unfold dn
  rw [norm_mul]
  have h1 := norm_integral_le_of_norm_le_const (ae_bandMeasure_of_forall hl w (hC d))
  calc ‖∫ a, dnI y e Θ d a ∂mb k i w‖ * ‖exp ((i : ℂ) / 2 * (lnd d : ℂ))‖
      ≤ (C * hh d ^ r * (mb k i w).real Set.univ) * (Real.exp (i * c0) * hh d ^ (i * c0)) :=
        mul_le_mul h1 (exp_le hh2 c0 h d) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem inv_dn (hl : IdeleLogNormProperties k) (hb : BlockMatrixIdentities (Ad k) i l) (w y : ℝ) {z : (Ad k)ˣ} {c : ℂ} {e : G k i → ℂ} {Θ : G k (i + l) → ℂ} (hP : PP z c Θ) :
    IsInvariantRationalUnipotentFromRow l (dn w y e Θ) := by
  intro γ d _
  unfold dn dnI
  rw [logNormDet_mul₅ hl, logNormDet_rational₃ hl, zero_add]
  congr 2
  funext a
  have := th_rat hb hP 1 γ a d
  rw [map_one, one_mul] at this
  rw [this]

end GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay
