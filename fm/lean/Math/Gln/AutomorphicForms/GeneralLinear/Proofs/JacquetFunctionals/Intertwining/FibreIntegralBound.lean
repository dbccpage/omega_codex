import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwining.AnnulusCutoffDerivative

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries GeneralLinearForms.Proofs₂.CellWordDerivatives

variable {𝕜 : Type} [RCLike 𝕜]

def bb (y : 𝕜) : ℝ := (Metric.closedBall (0 : 𝕜) 2).indicator (fun _ => (1 : ℝ)) y

theorem four_lt_ss_of_two_lt_norm_snd {t y : 𝕜} (h : 2 < ‖y‖) : 4 < ss (t, y) := by
  simp only [ss]; nlinarith [sq_nonneg ‖t‖]

theorem four_lt_ss_of_two_lt_norm_fst {t y : 𝕜} (h : 2 < ‖t‖) : 4 < ss (t, y) := by
  simp only [ss]; nlinarith [sq_nonneg ‖y‖]

theorem bbd {F : Type} [NormedAddCommGroup F] (G : 𝕜 × 𝕜 → F) (hG : Continuous G) (hs : ∀ v, G v ≠ 0 → ss v ≤ 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t y, ‖G (t, y)‖ ≤ K * bb y := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hc : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : 𝕜 × 𝕜) 2) fun v hv => ?_
    by_contra h
    apply hv
    have h4 := hs v h
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    constructor
    · by_contra h2; linarith [four_lt_ss_of_two_lt_norm_fst (t := v.1) (y := v.2) (not_le.1 h2)]
    · by_contra h2; linarith [four_lt_ss_of_two_lt_norm_snd (t := v.1) (y := v.2) (not_le.1 h2)]
  obtain ⟨K, hK⟩ := hG.bounded_above_of_compact_support hc
  have k0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0)
  refine ⟨K, k0, fun t y => ?_⟩
  by_cases hy : ‖y‖ ≤ 2
  · have : bb y = 1 := by unfold bb; rw [Set.indicator_of_mem (by simpa using hy)]
    rw [this, mul_one]; exact hK _
  · have : G (t, y) = 0 := by
      by_contra h
      linarith [hs _ h, four_lt_ss_of_two_lt_norm_snd (t := t) (not_le.1 hy)]
    rw [this, norm_zero]
    unfold bb
    exact mul_nonneg k0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem integrable_fibre_majorant : Integrable (bb : 𝕜 → ℝ) μ := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  unfold bb
  exact (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall

def FibreIntegral₃ (H : 𝕜 × 𝕜 → ℂ) (t : 𝕜) : ℂ := ∫ y, H (t, y) ∂μ

theorem int_of {F : Type} [NormedAddCommGroup F] (G : 𝕜 × 𝕜 → F) (hG : Continuous G) (hs : ∀ v, G v ≠ 0 → ss v ≤ 4) (t : 𝕜) :
    Integrable (fun y => G (t, y)) μ := by
  obtain ⟨K, -, hK⟩ := bbd G hG hs
  refine ((integrable_fibre_majorant μ).const_mul K).mono' ?_ (Eventually.of_forall fun y => hK t y)
  exact (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

theorem IsSmoothAnnulusCutoff.int {H : 𝕜 × 𝕜 → ℂ} (hH : IsSmoothAnnulusCutoff H) (t : 𝕜) : Integrable (fun y => H (t, y)) μ :=
  int_of μ H hH.1.continuous (fun v hv => (hH.2 v hv).2) t

theorem IsSmoothAnnulusCutoff.fd_supp {H : 𝕜 × 𝕜 → ℂ} (hH : IsSmoothAnnulusCutoff H) (v : 𝕜 × 𝕜) (h : fderiv ℝ H v ≠ 0) : ss v ≤ 4 := by
  by_contra h4
  apply h
  refine ContinuousLinearMap.ext fun w => ?_
  by_contra hw
  exact h4 ((hH.fd w).2 v hw).2

theorem IsSmoothAnnulusCutoff.fd_cont {H : 𝕜 × 𝕜 → ℂ} (hH : IsSmoothAnnulusCutoff H) : Continuous (fderiv ℝ H) := hH.1.continuous_fderiv (by simp [tp])

theorem Ps_has {H : 𝕜 × 𝕜 → ℂ} (hH : IsSmoothAnnulusCutoff H) (t : 𝕜) :
    HasFDerivAt (FibreIntegral₃ μ H) (∫ y, (fderiv ℝ H (t, y)).comp (ContinuousLinearMap.inl ℝ 𝕜 𝕜) ∂μ) t := by
  obtain ⟨K, k0, hK⟩ := bbd (fderiv ℝ H) hH.fd_cont hH.fd_supp
  have cF : ∀ x : 𝕜, Continuous fun y => (fderiv ℝ H (x, y)).comp (ContinuousLinearMap.inl ℝ 𝕜 𝕜) := fun x =>
    (hH.fd_cont.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x y => H (x, y)) (F' := fun x y => (fderiv ℝ H (x, y)).comp (ContinuousLinearMap.inl ℝ 𝕜 𝕜)) (bound := fun y => K * bb y) (s := Set.univ) Filter.univ_mem ?_ (hH.int μ t)
    (cF t).aestronglyMeasurable ?_ ((integrable_fibre_majorant μ).const_mul K) ?_
  · exact Eventually.of_forall fun x => (hH.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y x _ => ?_
    refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ 𝕜 𝕜) (norm_nonneg _)) ?_
    rw [mul_one]; exact hK x y
  · refine Eventually.of_forall fun y x _ => ?_
    have d : DifferentiableAt ℝ H (x, y) := hH.1.contDiffAt.differentiableAt (by simp [tp])
    exact d.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)

theorem Ps_fd {H : 𝕜 × 𝕜 → ℂ} (hH : IsSmoothAnnulusCutoff H) (t e : 𝕜) : fderiv ℝ (FibreIntegral₃ μ H) t e = FibreIntegral₃ μ (fun v => fderiv ℝ H v (e, 0)) t := by
  rw [(Ps_has μ hH t).fderiv, ContinuousLinearMap.integral_apply]
  · rfl
  · refine int_of μ (fun v => (fderiv ℝ H v).comp (ContinuousLinearMap.inl ℝ 𝕜 𝕜)) (hH.fd_cont.clm_comp continuous_const) (fun v hv => ?_) t
    refine hH.fd_supp v fun h0 => hv ?_
    simp [h0]

def ScaledReOrIm (𝕜 : Type) [RCLike 𝕜] (b : Bool) : ℂ →L[ℝ] (𝕜 →L[ℝ] ℂ) :=
  (ContinuousLinearMap.id ℝ ℂ).smulRight (Complex.ofRealCLM.comp (if b then RCLike.imCLM else RCLike.reCLM) : 𝕜 →L[ℝ] ℂ)
def eb (𝕜 : Type) [RCLike 𝕜] (b : Bool) : 𝕜 := if b then RCLike.I else 1

theorem Ps_fderiv {H : 𝕜 × 𝕜 → ℂ} (hH : IsSmoothAnnulusCutoff H) :
    fderiv ℝ (FibreIntegral₃ μ H) = fun t => ∑ b : Bool, ScaledReOrIm 𝕜 b (FibreIntegral₃ μ (fun v => fderiv ℝ H v (eb 𝕜 b, 0)) t) := by
  funext t
  ext e
  have he : e = (RCLike.re e : ℝ) • (1 : 𝕜) + (RCLike.im e : ℝ) • (RCLike.I : 𝕜) := by
    rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.re_add_im]
  conv_lhs => rw [he]
  rw [map_add, map_smul, map_smul, Ps_fd μ hH, Ps_fd μ hH]
  simp [ScaledReOrIm, eb, mul_comm]
  ring

theorem contDiff_nat_fibreIntegral : ∀ (N : ℕ) (H : 𝕜 × 𝕜 → ℂ), IsSmoothAnnulusCutoff H → ContDiff ℝ N (FibreIntegral₃ μ H) := by
  intro N
  induction N with
  | zero =>
    intro H hH
    refine contDiff_zero.2 ?_
    exact continuous_iff_continuousAt.2 fun t => (Ps_has μ hH t).continuousAt
  | succ N ih =>
    intro H hH
    have : ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [this, contDiff_succ_iff_fderiv]
    refine ⟨fun t => (Ps_has μ hH t).differentiableAt, by simp, ?_⟩
    rw [Ps_fderiv μ hH]
    exact ContDiff.sum fun b _ => (ScaledReOrIm 𝕜 b).contDiff.comp (ih _ (hH.fd _))

theorem contDiff_fibreIntegral {H : 𝕜 × 𝕜 → ℂ} (hH : IsSmoothAnnulusCutoff H) : ContDiff ℝ tp (FibreIntegral₃ μ H) := contDiff_infty.2 fun N => contDiff_nat_fibreIntegral μ N H hH

theorem Ps_sum {ι : Type} (s : Finset ι) (T : ι → 𝕜 × 𝕜 → ℂ) (hT : ∀ i ∈ s, IsSmoothAnnulusCutoff (T i)) :
    FibreIntegral₃ μ (fun v => ∑ i ∈ s, T i v) = fun t => ∑ i ∈ s, FibreIntegral₃ μ (T i) t := by
  funext t
  exact integral_finsetSum s fun i hi => (hT i hi).int μ t

theorem Ps_zero {H : 𝕜 × 𝕜 → ℂ} (hH : IsSmoothAnnulusCutoff H) (t : 𝕜) (ht : 2 < ‖t‖) : FibreIntegral₃ μ H t = 0 := by
  unfold FibreIntegral₃
  have : ∀ y, H (t, y) = 0 := fun y => by
    by_contra h
    linarith [(hH.2 _ h).2, four_lt_ss_of_two_lt_norm_fst (t := t) (y := y) ht]
  simp [this]

theorem Ps_le {H : 𝕜 × 𝕜 → ℂ} (K : ℝ) (hK : ∀ v, ‖H v‖ ≤ K) (hs : ∀ v, H v ≠ 0 → ss v ≤ 4) (t : 𝕜) : ‖FibreIntegral₃ μ H t‖ ≤ K * ∫ y, bb y ∂μ := by
  have k0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_fibre_majorant μ).const_mul K) (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ 2
  · have : bb y = 1 := by unfold bb; rw [Set.indicator_of_mem (by simpa using hy)]
    rw [this, mul_one]; exact hK _
  · have : H (t, y) = 0 := by
      by_contra h
      linarith [hs _ h, four_lt_ss_of_two_lt_norm_snd (t := t) (not_le.1 hy)]
    rw [this, norm_zero]
    unfold bb
    exact mul_nonneg k0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

end GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
