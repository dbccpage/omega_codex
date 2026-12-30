import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InvariantPairing.BandIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantPairingConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.BandIdentityComparison (logDet_mul_eq_add₂ logDet_continuous logDet_rational measurableSet_logDet_mem_Icc)

variable {k : Type} [Field k] [NumberField k] {n : ℕ} [AdeleTopologyProperties k]

theorem translate_mul_conj_invariant {ω : (Ad k)ˣ → ℂ} {a b : G k n → ℂ} (hω : ∀ z, ‖ω z‖ = 1) (ha : Au ω a) (hb : Au ω b) (y : G k n) :
    IsMeasurableCentralInvariant₂ (fun g => a (g * y) * conj (b g)) := by
  refine ⟨(ha.1.1.comp (continuous_mul_const y)).measurable.mul (continuous_conj.comp hb.1.1).measurable, fun γ g h => ?_, fun z g => ?_⟩
  · show a (rat γ * g * y) * conj (b (rat γ * g)) = _
    rw [mul_assoc, ha.2.1 γ _ h, hb.2.1 γ _ h]
  · show a (blockScalarDiagonal n z * g * y) * conj (b (blockScalarDiagonal n z * g)) = _
    rw [mul_assoc, ha.2.2, hb.2.2, map_mul]
    have : ω z * conj (ω z) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
    linear_combination (a (g * y) * conj (b g)) * this

theorem exists_bound_translate_mul_conj {ω : (Ad k)ˣ → ℂ} {a b : G k n → ℂ} (ha : Au ω a) (hb : Au ω b) : ∃ C, ∀ y g, ‖a (g * y) * conj (b g)‖ ≤ C := by
  obtain ⟨A, hA⟩ := ha.1.2
  obtain ⟨B, hB⟩ := hb.1.2
  refine ⟨A * B, fun y g => ?_⟩
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA 1))

theorem zero_of (l : AllIdeleLogNormProperties) (hq : ReductionTheoryDef4) (hb : BandVolumeFinite) (hn : 0 < n) {ω : (Ad k)ˣ → ℂ} {a : G k n → ℂ} (hω : ∀ z, ‖ω z‖ = 1) (ha : Au ω a)
    (h : ∫ g, ‖a g‖ ^ 2 ∂mb k n 1 = 0) : a = 0 := by
  obtain ⟨A, hA⟩ := ha.1.2
  have := isFiniteMeasure_mb_one (k := k) hb hn
  have hint : Integrable (fun g => ‖a g‖ ^ 2) (mb k n 1) :=
    Integrable.of_bound (ha.1.1.norm.pow 2).measurable.aestronglyMeasurable (A ^ 2) (Eventually.of_forall fun g => by
      rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hA g) 2)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg _) hint).1 h
  have sm : MeasurableSet {g : G k n | lnd g ∈ Set.Ico (0 : ℝ) 1} := (logDet_continuous l).measurable measurableSet_Ico
  have h2 : ∀ᵐ g ∂qm k n n, g ∈ {g : G k n | lnd g ∈ Set.Ico (0 : ℝ) 1} → a g = 0 := by
    refine (ae_restrict_iff' sm).1 ?_
    filter_upwards [h1] with g hg
    simpa using hg
  set f : G k n → ℝ≥0∞ := {g : G k n | lnd g ∈ Set.Ico (0 : ℝ) 1}.indicator (fun g => ‖a g‖ₑ) with hf
  have fm : Measurable f := ha.1.1.measurable.enorm.indicator sm
  have h3 := (hq k n n).2.2.1 f fm
  have h4 : ∫⁻ g, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow n γ}, f (rat γ.1 * g) ∂qm k n n = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [h2] with g hg
    refine ENNReal.tsum_eq_zero.2 fun γ => ?_
    simp only [hf, Set.indicator, Set.mem_ofPred_eq, logDet_mul_eq_add₂ l, logDet_rational l, zero_add, ha.2.1 γ.1 g γ.2]
    split_ifs with hh
    · rw [hg hh]; simp
    · rfl
  rw [h4, lintegral_eq_zero_iff fm] at h3
  have Uo : IsOpen {g : G k n | lnd g ∈ Set.Ioo (0 : ℝ) 1 ∧ a g ≠ 0} :=
    (isOpen_Ioo.preimage (logDet_continuous l)).inter (isOpen_ne.preimage ha.1.1)
  have U0 : (Measure.haar : Measure (G k n)) {g : G k n | lnd g ∈ Set.Ioo (0 : ℝ) 1 ∧ a g ≠ 0} = 0 := by
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 h3)
    show ¬ f g = 0
    have : g ∈ {g : G k n | lnd g ∈ Set.Ico (0 : ℝ) 1} := ⟨hg.1.1.le, hg.1.2⟩
    rw [hf, Set.indicator_of_mem this]
    simpa using hg.2
  replace U0 := (Uo.measure_eq_zero_iff (μ := (Measure.haar : Measure (G k n)))).1 U0
  funext g
  by_contra hg
  have : blockScalarDiagonal n (RankinSelbergDefinitions.zr k ((1 / 2 - lnd g) / n)) * g ∈ {g : G k n | lnd g ∈ Set.Ioo (0 : ℝ) 1 ∧ a g ≠ 0} := by
    refine ⟨?_, ?_⟩
    · rw [logDet_mul_eq_add₂ l, logNormDet_scalar_realIdele l hn]; constructor <;> norm_num
    · rw [ha.2.2]
      exact mul_ne_zero (fun h0 => by have := hω (RankinSelbergDefinitions.zr k ((1 / 2 - lnd g) / n)); rw [h0] at this; simp at this) hg
  rw [U0] at this
  exact this

theorem main : ReductionTheory.ReductionTheoryDef4 → ReductionTheory.St_right → ReductionTheory.St_trans → GodementJacquet.BandVolumeFinite → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → St_pi := by
  intro hq hR _ hb l _ _ _ _ _ _ _ _ _ _ k _ _ _ n ω a a' b hn hω ha ha' hbb
  have fin := isFiniteMeasure_mb_one (k := k) hb hn
  have pm : ∀ F : G k n → ℂ, per 0 F = ∫ g, F g ∂mb k n 1 := period_zero_eq_integral_band l hR hb hn
  have sq : TranslatedInnerProduct a a 1 = ((∫ g, ‖a g‖ ^ 2 ∂mb k n 1 : ℝ) : ℂ) := by
    unfold TranslatedInnerProduct
    rw [pm, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show a (g * 1) * conj (a g) = _
    rw [mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨⟨?_, ?_⟩, fun c => ?_, fun y => ?_, ?_, fun h0 => ?_, fun x y => ?_⟩
  · obtain ⟨C, hC⟩ := exists_bound_translate_mul_conj ha hbb
    have e : TranslatedInnerProduct a b = fun y => ∫ g, a (g * y) * conj (b g) ∂mb k n 1 := funext fun y => pm _
    rw [e]
    refine continuous_of_dominated (bound := fun _ => C) (fun y => (translate_mul_conj_invariant hω ha hbb y).m.aestronglyMeasurable)
      (fun y => Eventually.of_forall fun g => hC y g) (integrable_const C) (Eventually.of_forall fun g => ?_)
    exact (ha.1.1.comp (continuous_const_mul g)).mul continuous_const
  · obtain ⟨C, hC⟩ := exists_bound_translate_mul_conj ha hbb
    refine ⟨C * (mb k n 1).real Set.univ, fun y => ?_⟩
    unfold TranslatedInnerProduct
    rw [pm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => hC y g)
  · funext y
    obtain ⟨C, hC⟩ := exists_bound_translate_mul_conj ha hbb
    obtain ⟨C', hC'⟩ := exists_bound_translate_mul_conj ha' hbb
    show TranslatedInnerProduct (c • a + a') b y = c * TranslatedInnerProduct a b y + TranslatedInnerProduct a' b y
    unfold TranslatedInnerProduct
    rw [pm, pm, pm, ← integral_const_mul, ← integral_add ((intg hb hn (translate_mul_conj_invariant hω ha hbb y).m (hC y)).const_mul c) (intg hb hn (translate_mul_conj_invariant hω ha' hbb y).m (hC' y))]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show (c * a (g * y) + a' (g * y)) * conj (b g) = _
    ring
  · have := per_tr l hR hb hn (translate_mul_conj_invariant hω hbb ha y⁻¹) y
    unfold TranslatedInnerProduct
    rw [← this, pm, pm, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show conj (a (g * y) * conj (b g)) = b (g * y * y⁻¹) * conj (a (g * y))
    rw [map_mul, Complex.conj_conj, mul_inv_cancel_right, mul_comm]
  · rw [sq, Complex.ofReal_re]
    exact integral_nonneg fun g => sq_nonneg _
  · rw [sq, Complex.ofReal_eq_zero] at h0
    exact zero_of l hq hb hn hω ha h0
  · have := per_tr l hR hb hn (translate_mul_conj_invariant hω ha hbb y) x
    unfold TranslatedInnerProduct
    rw [← this]
    congr 1
    funext g
    show a (g * (x * y * x⁻¹) * x) * conj (b (g * x)) = a (g * x * y) * conj (b (g * x))
    congr 2
    group

end GeneralLinearForms.Proofs₂.InvariantPairingConstruction
