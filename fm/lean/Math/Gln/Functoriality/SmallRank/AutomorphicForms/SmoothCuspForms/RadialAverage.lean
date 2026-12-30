import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.SmoothingBound
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.ArchimedeanConvolution
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.AdelicData
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Calculus
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance mulRMeas : MeasurableSpace (Multiplicative ℝ) := borel _
instance mulRBorel : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
theorem exJ {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) :
    ∃ J : Subgroup (GF K n), IsOpen (J : Set (GF K n)) ∧ IsCompact (J : Set (GF K n)) ∧ J ≤ U :=
  ⟨U ⊓ Loc.Kf K (Fin n), hU.inter NumberFieldFlath.Kf_open, Loc.Kf_compact.of_isClosed_subset
    ((U.isClosed_of_isOpen hU).inter (Subgroup.isClosed_of_isOpen _ NumberFieldFlath.Kf_open)) inter_subset_right, inf_le_left⟩
theorem tG_one_pow_eq_mul (k : GF K n) (m : ℕ) : AutomorphicRepresentationsGL.tG (((1, k ^ m) : G K n)) = m * AutomorphicRepresentationsGL.tG ((1, k) : G K n) := by
  induction m with
  | zero =>
    have := AutomorphicRepresentationsGL.logNormDet_mul (1 : G K n) 1
    rw [mul_one] at this
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    show AutomorphicRepresentationsGL.tG (1 : G K n) = 0
    linarith
  | succ m ih =>
    rw [show ((1, k ^ (m + 1)) : G K n) = (1, k ^ m) * (1, k) by simp [pow_succ], AutomorphicRepresentationsGL.logNormDet_mul, ih]; push_cast; ring
theorem tG_eq_zero_of_mem_compact {J : Subgroup (GF K n)} (Jc : IsCompact (J : Set (GF K n))) {k} (hk : k ∈ J) : AutomorphicRepresentationsGL.tG ((1, k) : G K n) = 0 := by
  obtain ⟨R, hR⟩ := Jc.exists_bound_of_continuousOn (f := fun k : GF K n => AutomorphicRepresentationsGL.tG ((1, k) : G K n))
    (AutomorphicRepresentationsGL.continuous_logNormDet.comp (continuous_const.prodMk continuous_id)).continuousOn
  by_contra h
  obtain ⟨m, hm⟩ := exists_nat_gt (R / |AutomorphicRepresentationsGL.tG ((1, k) : G K n)|)
  have := hR _ (J.pow_mem hk m)
  simp only [Real.norm_eq_abs, tG_one_pow_eq_mul, abs_mul, Nat.abs_cast] at this
  rw [div_lt_iff₀ (abs_pos.2 h)] at hm
  linarith
theorem norm_iteratedFDeriv_comp_smul_le {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : A → E} (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 ≤ r) (x : A) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z => f (r • z)) x‖ ≤ ‖iteratedFDeriv ℝ i f (r • x)‖ * r ^ i := by
  have h1 := RankinSelbergTheory.A1.norm_aff (s := univ) isOpen_univ hf.contDiffOn (r • ContinuousLinearMap.id ℝ A) 0 (x := x) (mem_univ _) i
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, add_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ i) (norm_nonneg _))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr ContinuousLinearMap.norm_id_le
def Φm : (Fin n → Fin n → ArchimedeanCompletionProduct K) →L[ℝ] ArchimedeanMatrixAlgebra₂ K n := LinearMap.toContinuousLinearMap
  { toFun := fun M => (fun w => Matrix.of fun i j => (M i j).1 w, fun w => Matrix.of fun i j => (M i j).2 w)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
theorem testFunction_archimedeanMatrix (g : G1 K (Fin n)) : Φm (FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj g)) = rI (g : G K n).1 := by
  conv_rhs => rw [← FlathNumberField.tG_jG_eq_self (g : G K n)]
  rfl
def ST (T : ℝ) : Set (Multiplicative ℝ) := {t | |t.toAdd| ≤ T}
theorem ST_cpt (T : ℝ) : IsCompact (ST T) := by
  have : ST T = Multiplicative.ofAdd '' Icc (-T) T := by
    ext t; simp only [ST, mem_ofPred_eq, mem_image, mem_Icc, abs_le]
    exact ⟨fun h => ⟨t.toAdd, h, rfl⟩, fun ⟨x, h, e⟩ => e ▸ h⟩
  rw [this]; exact isCompact_Icc.image continuous_ofAdd
theorem ST_closed (T : ℝ) : IsClosed (ST T) := (ST_cpt T).isClosed
def TruncatedRadialAverage (a : ArchimedeanMatrixAlgebra₂ K n → ℂ) (s : ℂ) (T : ℝ) (l : Measure (Multiplicative ℝ)) (M : ArchimedeanMatrixAlgebra₂ K n) : ℂ :=
  ∫ t, ((ST T).indicator 1 t * Complex.exp (s * t.toAdd)) * a (Real.exp t.toAdd • M) ∂l
theorem contDiff_Aq {a : ArchimedeanMatrixAlgebra₂ K n → ℂ} (ha : ContDiff ℝ ∞ a) (s : ℂ) (T : ℝ) (l : Measure (Multiplicative ℝ))
    [IsFiniteMeasureOnCompacts l] : ContDiff ℝ ∞ (TruncatedRadialAverage a s T l) := by
  rw [contDiff_iff_contDiffAt]; intro M0
  let k : Multiplicative ℝ → ℂ := fun t => (ST T).indicator 1 t * Complex.exp (s * t.toAdd)
  have kc : Measurable k := ((measurable_const.indicator (ST_closed T).measurableSet)).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_toAdd))).measurable
  have kb : ∀ t, ‖k t‖ ≤ (ST T).indicator (fun _ => Real.exp (|s.re| * T)) t := fun t => by
    by_cases ht : t ∈ ST T
    · simp only [k, indicator_of_mem ht, Pi.one_apply, one_mul, Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have := abs_le.1 (show |t.toAdd| ≤ T from ht)
      nlinarith [abs_nonneg s.re, le_abs_self s.re, neg_abs_le s.re]
    · simp [k, indicator_of_notMem ht]
  have so := Metric.isOpen_ball (x := (0 : ArchimedeanMatrixAlgebra₂ K n)) (ε := ‖M0‖ + 1)
  have d : ∀ t : Multiplicative ℝ, ContDiffOn ℝ ∞ (fun M => k t * a (Real.exp t.toAdd • M)) (Metric.ball 0 (‖M0‖ + 1)) :=
    fun t => (contDiff_const.mul (ha.comp (contDiff_const_smul _))).contDiffOn
  have m : ∀ M ∈ Metric.ball (0 : ArchimedeanMatrixAlgebra₂ K n) (‖M0‖ + 1),
      AEStronglyMeasurable (fun t : Multiplicative ℝ => k t * a (Real.exp t.toAdd • M)) l := fun M _ =>
    (kc.mul (ha.continuous.comp ((Real.continuous_exp.comp continuous_toAdd).smul continuous_const)).measurable).aestronglyMeasurable
  have b : ∀ i, ∃ b, Integrable b l ∧ ∀ t, ∀ M ∈ Metric.ball (0 : ArchimedeanMatrixAlgebra₂ K n) (‖M0‖ + 1),
      ‖iteratedFDeriv ℝ i (fun M => k t * a (Real.exp t.toAdd • M)) M‖ ≤ b t := fun i => by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ArchimedeanMatrixAlgebra₂ K n) (Real.exp T * (‖M0‖ + 1))).exists_bound_of_continuousOn
      ((ha.continuous_iteratedFDeriv (RankinSelbergTheory.A1.le_inf i)).norm.continuousOn)
    refine ⟨(ST T).indicator (fun _ => Real.exp (|s.re| * T) * (|C| * (Real.exp T) ^ i)),
      (integrableOn_const ((ST_cpt T).measure_lt_top.ne)).integrable_indicator (ST_closed T).measurableSet, fun t M hM => ?_⟩
    by_cases ht : t ∈ ST T
    · rw [indicator_of_mem ht]
      have e : (fun M => k t * a (Real.exp t.toAdd • M)) = k t • fun M => a (Real.exp t.toAdd • M) := rfl
      rw [e, iteratedFDeriv_const_smul_apply ((show ContDiff ℝ ∞ (fun M => a (Real.exp t.toAdd • M)) from
        ha.comp (contDiff_const_smul _)).contDiffAt.of_le (RankinSelbergTheory.A1.le_inf i)), norm_smul]
      have h1 := norm_iteratedFDeriv_comp_smul_le ha (Real.exp_pos t.toAdd).le M i
      have tT : t.toAdd ≤ T := (abs_le.1 (show |t.toAdd| ≤ T from ht)).2
      have h2 : ‖Real.exp t.toAdd • M‖ ≤ Real.exp T * (‖M0‖ + 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.2 tT) (le_of_lt (mem_ball_zero_iff.1 hM)) (norm_nonneg _) (Real.exp_pos _).le
      have h3 := (hC _ (mem_closedBall_zero_iff.2 h2)).trans (le_abs_self C)
      rw [norm_norm] at h3
      have h5 := kb t; rw [indicator_of_mem ht] at h5
      refine mul_le_mul h5 (h1.trans (mul_le_mul h3 (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 tT) i)
        (by positivity) (abs_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le
    · have : (fun M => k t * a (Real.exp t.toAdd • M)) = 0 := funext fun M => by simp [k, indicator_of_notMem ht]
      rw [this, indicator_of_notMem ht]
      show ‖iteratedFDeriv ℝ i (fun _ : ArchimedeanMatrixAlgebra₂ K n => (0 : ℂ)) M‖ ≤ 0
      rw [iteratedFDeriv_fun_zero]; simp
  exact RankinSelbergTheory.A1.at_of so (RankinSelbergTheory.A1.smooth_int so d m b).1 (mem_ball_zero_iff.2 (by linarith [norm_nonneg M0]))
end RankinSelbergTheory.S1
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem pF_jG_formula (g : G K n) : FlathNumberField.pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jG g) = g.2 := by
  conv_rhs => rw [← FlathNumberField.tG_jG_eq_self g]
  rfl
theorem archMatrix_adelicMap_apply (g : G K n) (i j) : FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jG g) i j = ((jG g).val i j).1 := rfl
theorem snd_scalar_archIdele (t : ℝ) : (scA (aI t) : G K n).2 = 1 := by
  ext i j; simp [scA, aI, GeneralLinearGroup.scalar]
theorem rI_scA_eq_exp_smul_one (t : ℝ) : rI ((scA (aI t) : G K n).1) = Real.exp t • (1 : ArchimedeanMatrixAlgebra₂ K n) := by
  ext w i j
  · simp [rI, scA, aI, GeneralLinearGroup.scalar, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, Matrix.one_apply, Matrix.diagonal_apply]
  · simp [rI, scA, aI, GeneralLinearGroup.scalar, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, Matrix.one_apply, ← Complex.ofReal_exp, Matrix.diagonal_apply]
theorem cexp_norm {s : ℂ} (hs : s.re = 0) (t : ℝ) : ‖Complex.exp (s * t)‖ = 1 := by
  rw [Complex.norm_exp]; simp [Complex.mul_re, hs]
theorem pj_eq_self_of_mem_compact {J : Subgroup (GF K n)} (Jc : IsCompact (J : Set (GF K n))) {k} (hk : k ∈ J) :
    ((AutomorphicRepresentationsGL.pj ((1, k) : G K n)) : G K n) = (1, k) := by
  simp [AutomorphicRepresentationsGL.pj, tG_eq_zero_of_mem_compact Jc hk, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]
theorem tG_scA_mul_eq {J : Subgroup (GF K n)} (Jc : IsCompact (J : Set (GF K n))) [NeZero n] (t : ℝ) (y : G1 K (Fin n))
    (hy : (y : G K n).2 ∈ J) : AutomorphicRepresentationsGL.tG ((((scA (aI t) : G K n).1 * (y : G K n).1), 1) : G K n) = t := by
  have e : ((((scA (aI t) : G K n).1 * (y : G K n).1), 1) : G K n) = scA (aI t) * (y : G K n) * (1, (y : G K n).2⁻¹) := by
    ext <;> simp [snd_scalar_archIdele]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  rw [e, AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.tG_scA_aI, AutomorphicRepresentationsGL.tG_eq_zero_of_mem_G1, tG_eq_zero_of_mem_compact Jc (J.inv_mem hy)]; ring
end RankinSelbergTheory.S1
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem bdd_conv (hn : 0 < n) (π : Cusp K (Fin n)) (hu : π.Unitary) (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure]
    {φ : G K n → ℂ} (hφ : φ ∈ π.1) {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (hf : Fix U φ)
    {a : ArchimedeanMatrixAlgebra₂ K n → ℂ} (ta : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) :
    ∃ C, ∀ g, ‖∫ x, a (rI x) * φ (g * (x, 1)) ∂ν‖ ≤ C := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, hs0, descentField1⟩ := hu
  obtain ⟨-, μ, D, hμ, hD, H⟩ := π.2
  obtain ⟨J, Jo, Jc, JU⟩ := exJ hU
  have hp : ∀ z, NumberFieldFlath.pjH (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n z) = z.2 := fun z => congrArg Prod.snd ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n).symm_apply_apply z)
  obtain ⟨l, d, hl, hid⟩ := archimedean_convolution_eq_integral μ ν (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n) hp Jo Jc
  have tc : Continuous fun x : ArchimedeanGL₃ K n => AutomorphicRepresentationsGL.tG ((x, 1) : G K n) := AutomorphicRepresentationsGL.continuous_logNormDet.comp (continuous_id.prodMk continuous_const)
  let at' : ArchimedeanGL₃ K n → ℂ := fun x => a (rI x) * Complex.exp (s * AutomorphicRepresentationsGL.tG ((x, 1) : G K n))
  have atc : LocalHarmonicAnalysis.StrongMultiplicityOne₂.Cc at' := ⟨(tcc ta).mul (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp tc))), (tcs ta).mul_right⟩
  obtain ⟨T, hT⟩ := (tcs ta).isCompact.exists_bound_of_continuousOn tc.continuousOn
  let β : G1 K (Fin n) → ℂ := fun y =>
    d * ∫ t, at' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n (t, y)).1 * (J : Set (GF K n)).indicator 1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n (t, y)).2 ∂l
  let A2 : (Fin n → Fin n → ArchimedeanCompletionProduct K) → ℂ := fun M => TruncatedRadialAverage a s T l (Φm M)
  let b : G1 K (Fin n) → ℂ := fun y => d * (J : Set (GF K n)).indicator 1 (y : G K n).2
  have e2 : ∀ (t : Multiplicative ℝ) (y : G1 K (Fin n)), (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n (t, y)).2 = (y : G K n).2 := fun t y => by
    show (scA (aI t.toAdd) * (y : G K n)).2 = _; rw [Prod.snd_mul, snd_scalar_archIdele, one_mul]
  have key : ∀ y, β y = A2 (FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj y)) * b y := fun y => by
    by_cases hy : (y : G K n).2 ∈ J
    · have ei : ∀ t : Multiplicative ℝ, at' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n (t, y)).1 * (J : Set (GF K n)).indicator 1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n (t, y)).2 =
          ((ST T).indicator 1 t * Complex.exp (s * t.toAdd)) * a (Real.exp t.toAdd • rI (y : G K n).1) := fun t => by
        rw [e2, indicator_of_mem hy, Pi.one_apply, mul_one]
        show a (rI ((scA (aI t.toAdd) : G K n).1 * (y : G K n).1)) *
          Complex.exp (s * AutomorphicRepresentationsGL.tG ((((scA (aI t.toAdd) : G K n).1 * (y : G K n).1), 1) : G K n)) = _
        rw [tG_scA_mul_eq Jc t.toAdd y hy, map_mul, rI_scA_eq_exp_smul_one, smul_one_mul]
        by_cases ht : t ∈ ST T
        · rw [indicator_of_mem ht, Pi.one_apply, one_mul, mul_comm]
        · rw [indicator_of_notMem ht, zero_mul, zero_mul]
          by_contra h0
          have := hT _ (subset_tsupport _ (show a (rI ((scA (aI t.toAdd) : G K n).1 * (y : G K n).1)) ≠ 0 by
            rw [map_mul, rI_scA_eq_exp_smul_one, smul_one_mul]; exact left_ne_zero_of_mul h0))
          rw [tG_scA_mul_eq Jc t.toAdd y hy, Real.norm_eq_abs] at this
          exact ht this
      simp only [β, A2, b, ei, testFunction_archimedeanMatrix, indicator_of_mem hy, Pi.one_apply, mul_one]
      rw [TruncatedRadialAverage]; ring
    · have : ∀ t : Multiplicative ℝ, at' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n (t, y)).1 * (J : Set (GF K n)).indicator 1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n (t, y)).2 = 0 :=
        fun t => by rw [e2, indicator_of_notMem hy, mul_zero]
      simp only [β, b, this, integral_zero, indicator_of_notMem hy, mul_zero]
  have βe : β = fun y => A2 (FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj y)) * b y := funext key
  have bc : Continuous b := continuous_const.mul ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩ continuous_const).comp
    (continuous_snd.comp continuous_subtype_val))
  have Φc : ContDiff ℝ ∞ (⇑(Φm (K := K) (n := n))) := by
    first | exact (Φm (K := K) (n := n)).contDiff | exact ContinuousLinearMap.contDiff _
  have A2c : ContDiff ℝ (⊤ : ℕ∞) A2 := (contDiff_Aq ta.1 s T l).comp Φc
  have hcβ : Continuous β := βe ▸ (A2c.continuous.comp (continuous_archimedeanMatrix₂.comp isClosedEmbedding_jj.continuous)).mul bc
  have hsβ : HasCompactSupport β := by
    refine HasCompactSupport.intro ((((LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n).toHomeomorph.isCompact_preimage.2 (atc.2.prod Jc))).image continuous_snd)
      fun y hy => ?_
    have : ∀ t : Multiplicative ℝ, at' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n (t, y)).1 * (J : Set (GF K n)).indicator 1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n (t, y)).2 = 0 :=
      fun t => by
        by_contra h0
        exact hy ⟨(t, y), ⟨subset_tsupport _ (left_ne_zero_of_mul h0), mem_of_indicator_ne_zero (right_ne_zero_of_mul h0)⟩, rfl⟩
    simp only [β, this, integral_zero, mul_zero]
  have ka := ker_of A2c (b := b) (C := ‖d‖) (fun g => by
      simp only [b, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      by_cases h : (g : G K n).2 ∈ J <;> simp [h])
    (fun y hy g => by
      simp only [b]
      rw [show (jj y) = jG (y : G K n) from rfl, pF_jG_formula] at hy
      rw [Subgroup.coe_mul, Prod.snd_mul, hy, one_mul]) hcβ hsβ key
  have pc : Continuous (FlathNumberField.pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (ι := Fin n)) := glMap_cont continuous_snd
  have aw : ∀ᶠ w in 𝓝 (1 : GL (Fin n) (ArchimedeanCompletionProduct K × FiniteAdeles₄ K)), FlathNumberField.pI (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) w = 1 →
      ∀ y z : G1 K (Fin n), jj y = w → β (y⁻¹ * z) = β z := by
    filter_upwards [(pc.tendsto' 1 1 (map_one _)).eventually (Jo.mem_nhds J.one_mem)] with w hw h1 y z e
    rw [key, key]
    have m : FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj (y⁻¹ * z)) = FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj z) := by
      have : FlathNumberField.pI (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj (y⁻¹ * z)) = FlathNumberField.pI (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj z) := by simp [e, h1]
      funext a b
      exact congrArg (fun g : GL (Fin n) (ArchimedeanCompletionProduct K) => g.val a b) this
    have hy : (y : G K n).2 ∈ J := by
      rw [← pF_jG_formula]; exact (show jj y = jG (y : G K n) from rfl) ▸ e ▸ hw
    rw [m]
    congr 1
    simp only [b]
    congr 1
    rw [Subgroup.coe_mul, Prod.snd_mul, InvMemClass.coe_inv, Prod.snd_inv]
    by_cases hz : (z : G K n).2 ∈ J
    · rw [indicator_of_mem hz, indicator_of_mem (J.mul_mem (J.inv_mem hy) hz)]; rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz (by simpa using J.mul_mem hy h)]
  obtain ⟨C, hC⟩ := smoothed_cusp_bounded_normOne μ hD ka aw (res1 φ) (H.1.1 ⟨φ, hφ, rfl⟩)
  refine ⟨C, fun g => ?_⟩
  have e1 : ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν =
      ∫ x, at' x * (fun y : G1 K (Fin n) => φ (g * y.1)) (NumberFieldFlath.pjH (x, 1)) ∂ν := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    show _ = a (rI x) * Complex.exp (s * AutomorphicRepresentationsGL.tG ((x, 1) : G K n)) * φ (g * (AutomorphicRepresentationsGL.pj ((x, 1) : G K n)).1)
    dsimp only
    conv_lhs => rw [← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj ((x, 1) : G K n)]
    rw [← mul_assoc, ← AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc, descentField1 φ hφ]; ring
  have hF : Continuous fun y : G1 K (Fin n) => φ (g * y.1) := (π.cont hφ).comp (continuous_const.mul continuous_subtype_val)
  have hFJ : ∀ k ∈ J, ∀ y : G1 K (Fin n), (fun y : G1 K (Fin n) => φ (g * y.1)) (y * NumberFieldFlath.pjH (1, k)) = φ (g * y.1) :=
    fun k hk y => by
      show φ (g * (y.1 * (AutomorphicRepresentationsGL.pj ((1, k) : G K n)).1)) = _
      rw [pj_eq_self_of_mem_compact Jc hk, ← mul_assoc, hf k (JU hk)]
  rw [e1, hid at' atc _ hF hFJ]
  have e4 : ∫ y, β y * φ (g * y.1) ∂μ = Complex.exp (s * AutomorphicRepresentationsGL.tG g) * CuspFormDecay.cv μ β (res1 φ) (AutomorphicRepresentationsGL.pj g) := by
    rw [CuspFormDecay.cv, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show β y * φ (g * y.1) = Complex.exp (s * AutomorphicRepresentationsGL.tG g) * (β y * φ ((AutomorphicRepresentationsGL.pj g).1 * y.1))
    conv_lhs => rw [← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj g]
    rw [show scA (aI (AutomorphicRepresentationsGL.tG g)) * ((AutomorphicRepresentationsGL.pj g : G K n)) * (y : G K n) = scA (aI (AutomorphicRepresentationsGL.tG g)) * ((AutomorphicRepresentationsGL.pj g : G K n) * (y : G K n)) from
      mul_assoc _ _ _, descentField1 φ hφ]
    simp only [β]; ring
  have e5 : ‖∫ y, β y * φ (g * y.1) ∂μ‖ ≤ C := by rw [e4, norm_mul, cexp_norm hs0, one_mul]; exact hC _
  exact e5
end RankinSelbergTheory.S1
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
set_option synthInstance.maxHeartbeats 400000 in
theorem isBoundedCuspidal_convolution (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] {φ : G K n → ℂ} (h : Cu φ) {a' : ArchimedeanGL₃ K n → ℂ}
    (ha : LocalHarmonicAnalysis.StrongMultiplicityOne₂.Cc a') : Cu fun g => ∫ y, a' y * φ (g * (y, 1)) ∂ν := by
  have eS : ∀ f : ArchimedeanGL₃ K n → ℂ, (∀ y ∉ tsupport a', f y = 0) → ∫ y in tsupport a', f y ∂ν = ∫ y, f y ∂ν :=
    fun f hf => setIntegral_eq_integral_of_forall_compl_eq_zero hf
  have z : ∀ (f : ArchimedeanGL₃ K n → ℂ) y, y ∉ tsupport a' → a' y * f y = 0 := fun f y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  refine ⟨⟨?_, fun γ g => ?_⟩, fun g b hb νU E q g' => ?_⟩
  · have := continuous_parametric_integral_of_continuous (μ := ν) (f := fun g y => a' y * φ (g * ((y, 1) : G K n)))
      ((ha.1.comp continuous_snd).mul (h.cont.comp (continuous_fst.mul (continuous_snd.prodMk continuous_const))))
      ha.2.isCompact
    exact this.congr fun g => eS _ fun y hy => z (fun y => φ (g * ((y, 1) : G K n))) y hy
  · simp only [mul_assoc, h.inv]
  · show ∫ u in E, (∫ y, a' y * φ ((u.1 * g').1 * g * (y, 1)) ∂ν) ∂νU = 0
    obtain ⟨Kc, hKc, hEK⟩ := q.2.2.2
    have : IsFiniteMeasure (νU.restrict E) := ⟨by simp [q.2.2.1]⟩
    haveI := q.1
    have hf : Continuous fun p : ↥(LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b)) × ArchimedeanGL₃ K n => a' p.2 * φ ((p.1.1 * g').1 * g * ((p.2, 1) : G K n)) :=
      (ha.1.comp continuous_snd).mul (h.cont.comp (((continuous_subtype_val.comp ((continuous_subtype_val.comp
        continuous_fst).mul continuous_const)).mul continuous_const).mul (continuous_snd.prodMk continuous_const)))
    have hi : Integrable (Function.uncurry fun u y => a' y * φ ((u.1 * g').1 * g * ((y, 1) : G K n)))
        ((νU.restrict E).prod (ν.restrict (tsupport a'))) := by
      rw [Measure.prod_restrict]
      exact (hf.continuousOn.integrableOn_compact (hKc.prod ha.2.isCompact)).mono_set (prod_mono hEK subset_rfl)
    calc ∫ u in E, (∫ y, a' y * φ ((u.1 * g').1 * g * (y, 1)) ∂ν) ∂νU
        = ∫ u in E, (∫ y in tsupport a', a' y * φ ((u.1 * g').1 * g * (y, 1)) ∂ν) ∂νU :=
          integral_congr_ae (.of_forall fun u => (eS _ fun y hy => z (fun y => φ ((u.1 * g').1 * g * ((y, 1) : G K n))) y hy).symm)
      _ = ∫ y in tsupport a', (∫ u in E, a' y * φ ((u.1 * g').1 * g * (y, 1)) ∂νU) ∂ν := integral_integral_swap hi
      _ = 0 := by
        refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
        rw [integral_const_mul]
        have := h.cuspidalTranslate (g * ((y, 1) : G K n)) b hb νU E q g'
        simp only [res1, LinearMap.funLeft_apply, SymplecticTransfer.rt, mul_assoc] at this ⊢
        rw [this, mul_zero]
end RankinSelbergTheory.S1
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.A1
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section
variable {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {a : ArchimedeanMatrixAlgebra₂ K n → ℂ} {φ : G K n → ℂ}
theorem lc_conv (g : G K n) : lc (fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν) g =ᶠ[𝓝 1]
    fun M => ∫ x, a (Ring.inverse M * rI x) * φ (g * (x, 1)) ∂ν := by
  refine mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun M hM => ?_
  obtain ⟨h, rfl⟩ := hM
  show lc _ g (rI h) = _
  rw [localChart_matrixRealisation]
  show _ = ∫ x, a (Ring.inverse (rI h) * rI x) * φ (g * (x, 1)) ∂ν
  rw [inverse_matrixRealisation]
  simp only [← map_mul]
  rw [← integral_mul_left_eq_self (fun x => a (rI (h⁻¹ * x)) * φ (g * (x, 1))) h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inv_mul_cancel_left]
  congr 2; ext <;> simp [mul_assoc]
theorem exists_smoothing_neighbourhood (ta : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) : ∃ (s0 S : Set (ArchimedeanMatrixAlgebra₂ K n)) (Kc : Set (ArchimedeanGL₃ K n)), IsOpen s0 ∧ (1 : ArchimedeanMatrixAlgebra₂ K n) ∈ s0 ∧
    IsCompact S ∧ s0 ⊆ S ∧ (∀ M ∈ S, IsUnit M) ∧ IsCompact Kc ∧ ∀ y ∉ Kc, ∀ M ∈ s0, a (Ring.inverse M * rI y) = 0 := by
  obtain ⟨W, hW, W1⟩ := exists_compact_mem_nhds (1 : ArchimedeanGL₃ K n)
  refine ⟨rI '' interior W, rI '' W, W * tsupport fun x => a (rI x), (isEmbedding_rI.isInducing.isOpenMap isOpen_range_rI) _ isOpen_interior,
    ⟨1, mem_interior_iff_mem_nhds.2 W1, map_one _⟩, hW.image isEmbedding_rI.continuous, image_mono interior_subset,
    ?_, hW.mul (tcs ta), ?_⟩
  · rintro _ ⟨h, -, rfl⟩; exact (Group.isUnit h).map rI
  · rintro y hy _ ⟨h, hh, rfl⟩
    rw [inverse_matrixRealisation, ← map_mul]
    by_contra c
    exact hy ⟨h, interior_subset hh, h⁻¹ * y, subset_tsupport _ c, by simp⟩
theorem cont_x (hc : Continuous φ) (g : G K n) : Continuous fun x : ArchimedeanGL₃ K n => φ (g * (x, 1)) :=
  hc.comp (continuous_const.mul (continuous_id.prodMk continuous_const))
theorem smooth_convolution_test (ta : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) (hc : Continuous φ) :
    Sm (fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν) := by
  obtain ⟨s0, S, Kc, so, s1, hS, s0S, Su, hK, hz⟩ := exists_smoothing_neighbourhood ta
  exact smoothFunction_of_contDiffAt_one fun g => ((iteratedFDeriv_convolution_eq_integral (ν := ν) ta.1 isEmbedding_rI.continuous (cont_x hc g) so s1 hS s0S Su hK hz).1).congr_of_eventuallyEq
    (lc_conv g)
theorem fix_conv {U : Subgroup (GF K n)} (hf : Fix U φ) : Fix U (fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν) :=
  fun u hu g => integral_congr_ae (.of_forall fun x => by
    simp only
    rw [← hf u hu (g * (x, 1))]; congr 2; ext <;> simp [mul_assoc])
set_option backward.isDefEq.respectTransparency false in
theorem iteratedFDeriv_convolution_bounded (hn : 0 < n) (π : Cusp K (Fin n)) (hu : π.Unitary) (hφ : φ ∈ π.1) {U : Subgroup (GF K n)}
    (hU : IsOpen (U : Set (GF K n))) (hf : Fix U φ) (ta : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) (i : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ g, ‖iteratedFDeriv ℝ i (lc (fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν) g) 1‖ ≤ B := by
  obtain ⟨s0, S, Kc, so, s1, hS, s0S, Su, hK, hz⟩ := exists_smoothing_neighbourhood ta
  obtain ⟨d, e, Cm, Cm0, hml⟩ := multilinear_norm_le_of_basis_bound (V := ArchimedeanMatrixAlgebra₂ K n) i
  let bτ : (Fin i → Fin d) → ArchimedeanMatrixAlgebra₂ K n → ℂ := fun τ R => iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * R)) 1 (e τ)
  have tb : ∀ τ, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test (bτ τ) := fun τ => by
    refine ⟨?_, HasCompactSupport.intro hK fun y hy => ?_⟩
    · have hm := (RankinSelbergTheory.A1.mixed (G := ψa a) (O := univ) Units.isOpen isOpen_univ (contDiffOn_units_prod_univ ta.1) isUnit_one i).1
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ArchimedeanMatrixAlgebra₂ K n) ℂ (e τ)).contDiff.comp (contDiffOn_univ.1 hm)
    · show iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * rI y)) 1 (e τ) = 0
      have : (fun M => a (Ring.inverse M * rI y)) =ᶠ[𝓝 1] fun _ => 0 :=
        mem_of_superset (so.mem_nhds s1) fun M hM => hz y hy M hM
      rw [(this.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]; rfl
  have hb : ∀ τ, ∃ C, ∀ g, ‖∫ x, bτ τ (rI x) * φ (g * (x, 1)) ∂ν‖ ≤ C := fun τ => bdd_conv hn π hu ν hφ hU hf (tb τ)
  choose C hC using hb
  refine ⟨Cm * ∑ τ, |C τ|, mul_nonneg Cm0 (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun g => ?_⟩
  have H := (iteratedFDeriv_convolution_eq_integral (ν := ν) ta.1 isEmbedding_rI.continuous (cont_x (π.cont hφ) g) so s1 hS s0S Su hK hz).2 i
  rw [((lc_conv g).iteratedFDeriv ℝ i).eq_of_nhds, H.2]
  refine hml _ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun τ => ?_
  rw [ContinuousMultilinearMap.integral_apply H.1]
  refine le_trans (le_of_eq ?_) ((hC τ g).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun τ => |C τ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ τ))))
  congr 1; refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, bτ]; ring
end
theorem scOf : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
    ∀ (ν : Measure (ArchimedeanGL₃ K n)), ν.IsHaarMeasure → ∀ φ ∈ π.1, ∀ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) → Fix U φ →
    ∀ a, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a → IsSmoothBoundedCuspidal fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν := by
  intro K _ _ n π hn hu ν hν φ hφ U hU hf a ta
  refine ⟨isBoundedCuspidal_convolution ν (cu_of_mem_cusp π hφ) ⟨tcc ta, tcs ta⟩, smooth_convolution_test ta (π.cont hφ), ⟨U, hU, fix_conv hf⟩, fun k => ?_⟩
  choose B hB0 hB using iteratedFDeriv_convolution_bounded (ν := ν) hn π hu hφ hU hf ta
  exact ⟨∑ i ∈ Finset.range (k + 1), B i, fun i hi g => (hB i g).trans
    (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_range.2 (by omega)))⟩
end RankinSelbergTheory.S1
end
end
