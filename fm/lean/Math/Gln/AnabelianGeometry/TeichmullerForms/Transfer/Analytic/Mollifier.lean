import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.TestFunctions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory Complex ComplexConjugate
open scoped ContDiff Convolution ENNReal

variable {d : ℕ} {M : RiemannDomain d} {f : M → ℂ} {ρ : (Fin d → ℂ) → ℝ} {x : Fin d → ℂ}

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : ℕ → α → ℂ} {a b c : α → ℂ}

structure TendstoL2 (μ : Measure α) (u : ℕ → α → ℂ) (a : α → ℂ) : Prop where
  memLp : ∀ n, MemLp (u n) 2 μ
  memLp_limit : MemLp a 2 μ
  tendsto : Tendsto (fun n => eLpNorm (u n - a) 2 μ) atTop (𝓝 0)

theorem inner_toLp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a b : α → H} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) : inner ℂ ha.toLp hb.toLp = ∫ x, inner ℂ (a x) (b x) ∂μ :=
  integral_congr_ae (ha.coeFn_toLp.comp₂ _ hb.coeFn_toLp)

theorem TendstoL2.integral_mul (h : TendstoL2 μ u a) (h' : TendstoL2 μ v b) (hc : MemLp c ⊤ μ) :
    Tendsto (fun n => ∫ x, c x * u n x * conj (v n x) ∂μ) atTop (𝓝 (∫ x, c x * a x * conj (b x) ∂μ)) := by
  let L := (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 hc.toLp
  have (a b : α → ℂ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      inner ℂ hb.toLp (L ha.toLp) = ∫ x, c x * a x * conj (b x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp, hc.coeFn_toLp,
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) hc.toLp ha.toLp] with x h1 h2 h3 h4
    simp [L, h1, h2, h3, h4]
  simpa only [Function.comp_apply, this] using
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h'.1 _ h'.2).2 h'.3).inner (𝕜 := ℂ)
      ((L.continuous.tendsto _).comp ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h.1 _ h.2).2 h.3))

theorem eLpNorm_two_sq (h : AEStronglyMeasurable a μ) : eLpNorm a 2 μ ^ 2 = ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero h

end

theorem eLpNorm_convolution_sub_le {G : (Fin d → ℂ) → ℂ} (hG : MemLp G 2) (b : ContDiffBump (0 : Fin d → ℂ))
    {ε : ℝ≥0∞} (h : ∀ y ∈ ball 0 b.rOut, eLpNorm (fun x => G (x - y) - G x) 2 volume ≤ ε) :
    eLpNorm (b.normed volume ⋆ G - G) 2 volume ≤ ε := by
  have hl := hG.locallyIntegrable one_le_two
  have hm := hG.aestronglyMeasurable
  have hb := (b.continuous_normed (μ := volume)).measurable.ennreal_ofReal
  let ν := volume.withDensity fun y => ENNReal.ofReal (b.normed volume y)
  have hν : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have : IsProbabilityMeasure ν := ⟨by
    simp [ν, ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (ae_of_all _ b.nonneg_normed),
      b.integral_normed]⟩
  have h1 x : (b.normed volume ⋆ G - G) x = ∫ y, G (x - y) - G x ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hb (by simp)]
    simp only [ENNReal.toReal_ofReal (b.nonneg_normed _), smul_sub]
    rw [integral_sub (by exact b.hasCompactSupport_normed.convolutionExists_left (.lsmul ℝ ℝ) b.continuous_normed hl x)
      (b.integrable_normed.smul_const _), b.integral_normed_smul]
    rfl
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq
    ((b.hasCompactSupport_normed.continuous_convolution_left _ b.continuous_normed hl).aestronglyMeasurable.sub hm)]
  calc _ ≤ ∫⁻ x, ∫⁻ y, ‖G (x - y) - G x‖ₑ ^ 2 ∂ν := lintegral_mono fun x => by
        have hx : AEStronglyMeasurable (fun y => G (x - y) - G x) ν :=
          ((hm.comp_measurePreserving (volume.measurePreserving_sub_left x)).sub aestronglyMeasurable_const).mono_ac hν
        rw [h1, ← eLpNorm_two_sq hx]
        gcongr
        exact (enorm_integral_le_lintegral_enorm _).trans
          ((eLpNorm_one_eq_lintegral_enorm hx).ge.trans (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))
    _ = ∫⁻ y, ∫⁻ x, ‖G (x - y) - G x‖ₑ ^ 2 ∂volume ∂ν := lintegral_lintegral_swap
        (((hm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume ν)).sub
          hm.comp_fst).enorm.pow_const 2)
    _ ≤ _ := lintegral_le_const <| (ae_withDensity_iff hb).2 <| ae_of_all _ fun y hy => by
        rw [← eLpNorm_two_sq (a := fun x => G (x - y) - G x)
          ((hm.comp_measurePreserving (measurePreserving_sub_right volume y)).sub hm)]
        gcongr
        exact h y (b.support_normed_eq (μ := volume) ▸ fun h0 => hy (by simp [h0]))

theorem tendsto_eLpNorm_convolution_sub {G : (Fin d → ℂ) → ℂ} (hG : MemLp G 2)
    {b : ℕ → ContDiffBump (0 : Fin d → ℂ)} (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((b n).normed volume ⋆ G - G) 2 volume) atTop (𝓝 0) := by
  let T : C(Fin d → ℂ, C(Fin d → ℂ, Fin d → ℂ)) := .curry ⟨fun q => q.2 - q.1, by fun_prop⟩
  have hT y : MeasurePreserving (T y) := measurePreserving_sub_right volume y
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun y => hG.comp_measurePreserving (hT y)) _
    (hG.comp_measurePreserving (hT 0))).1
      (((continuous_const (y := hG.toLp)).compMeasurePreservingLp T.continuous hT (by simp)).tendsto 0)
  rw [ENNReal.tendsto_nhds_zero] at this ⊢
  intro ε hε
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (this ε hε)
  filter_upwards [hb.eventually_le_const hr] with n hn
  exact eLpNorm_convolution_sub_le hG _ fun y hy => by simpa [T, Pi.sub_def] using h y (ball_subset_ball hn hy)

variable (M) in
structure Patch where
  s : (Fin d → ℂ) → M
  centre : Fin d → ℂ
  r : ℝ
  pos : 0 < r
  isSection : IsSection s (ball centre (r + r))
  bounded : ∃ K, IsCompact K ∧ s '' ball centre (r + r) ⊆ K

theorem exists_patch (p : M) : ∃ P : Patch M, P.s P.centre = p := by
  obtain ⟨K, hK, hp⟩ := exists_compact_mem_nhds p
  obtain ⟨r, hr, h, h'⟩ := exists_isSection_subset hp
  rw [← add_halves r] at h h'
  exact ⟨⟨_, _, _, half_pos hr, h, K, hK, h'⟩, sheet_proj p⟩

structure IsKernel (r : ℝ) (ρ : (Fin d → ℂ) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  subset : tsupport ρ ⊆ closedBall 0 r

theorem IsKernel.hasCompactSupport {r : ℝ} (h : IsKernel r ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.2

theorem IsKernel.fderiv_apply {r : ℝ} (h : IsKernel r ρ) (ξ : Fin d → ℂ) : IsKernel r (fderiv ℝ ρ · ξ) :=
  ⟨(h.1.fderiv_right le_rfl).clm_apply contDiff_const, (tsupport_fderiv_apply_subset ℝ ξ).trans h.2⟩

namespace Patch
variable (P : Patch M)

abbrev base : Set (Fin d → ℂ) := ball P.centre (P.r + P.r)

theorem subset_base {r : ℝ} (h : r ≤ P.r) : ball P.centre r ⊆ P.base := ball_subset_ball (by linarith [P.pos])

def read (f : M → ℂ) : (Fin d → ℂ) → ℂ := P.base.indicator fun x => f (P.s x)

def kernel (ρ : (Fin d → ℂ) → ℝ) (x : Fin d → ℂ) : M → ℂ := (P.s '' P.base).indicator fun q => ρ (x - M.proj q)

def mollify (ρ : (Fin d → ℂ) → ℝ) (f : M → ℂ) : (Fin d → ℂ) → ℂ := ρ ⋆ P.read f

theorem eLpNorm_read (f : M → ℂ) :
    eLpNorm (P.read f) 2 volume = eLpNorm f 2 (volume.restrict (P.s '' P.base)) := by
  rw [← P.isSection.measurePreserving.map_eq, P.isSection.measurableEmbedding.eLpNorm_map_measure, read,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball, ← map_comap_subtype_coe measurableSet_ball,
    (MeasurableEmbedding.subtype_coe measurableSet_ball).eLpNorm_map_measure]
  rfl

theorem memLp (h : IsLocallyL2 f) : MemLp f 2 (volume.restrict (P.s '' P.base)) :=
  let ⟨K, hK, hs⟩ := P.bounded
  (h K hK).mono_measure (Measure.restrict_mono_set _ hs)

theorem memLp_read (h : IsLocallyL2 f) : MemLp (P.read f) 2 := (P.eLpNorm_read f).trans_lt (P.memLp h)

theorem mollify_eq : P.mollify ρ f x = ∫ q, P.kernel ρ x q * f q := by
  simp only [mollify, convolution_lsmul_swap, kernel, read, real_smul, ← indicator_mul_left,
    ← indicator_mul_right _ fun y => (ρ (x - y) : ℂ)]
  rw [integral_indicator measurableSet_ball, integral_indicator P.isSection.isOpen_image.measurableSet,
    P.isSection.integral_image]
  exact setIntegral_congr_fun measurableSet_ball fun y hy => by simp only [P.isSection.proj_eq y hy]

variable {P}

theorem contDiff_mollify (hρ : IsKernel P.r ρ) (h : IsLocallyL2 f) : ContDiff ℝ ∞ (P.mollify ρ f) :=
  hρ.hasCompactSupport.contDiff_convolution_left _ hρ.1 ((P.memLp_read h).locallyIntegrable one_le_two)

theorem fderiv_mollify (hρ : IsKernel P.r ρ) (h : IsLocallyL2 f) (ξ : Fin d → ℂ) :
    fderiv ℝ (P.mollify ρ f) x ξ = P.mollify (fderiv ℝ ρ · ξ) f x := by
  have hl := (P.memLp_read h).locallyIntegrable one_le_two
  rw [mollify, ← convolution_flip,
    (hρ.hasCompactSupport.hasFDerivAt_convolution_right _ hl (hρ.1.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hl (hρ.hasCompactSupport.fderiv ℝ) (hρ.1.continuous_fderiv (by simp)),
    convolution_flip, mollify]

theorem isTest_kernel (hρ : IsKernel P.r ρ) (hx : x ∈ ball P.centre P.r) :
    IsTest (P.kernel ρ x) ∧ tsupport (P.kernel ρ x) ⊆ P.s '' P.base := by
  have h1 : tsupport (fun y => (ρ (x - y) : ℂ)) ⊆ closedBall x P.r :=
    closure_minimal (fun y hy => mem_closedBall_iff_norm'.2 <| mem_closedBall_zero_iff.1 <|
      hρ.2 (subset_tsupport _ (by simpa using hy))) isClosed_closedBall
  have h2 := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h1
  have h3 : _ ⊆ P.base := h1.trans (closedBall_subset_ball' (by linarith [mem_ball.1 hx]))
  have h4 := P.isSection.tsupport_indicator_subset h2 h3
  exact ⟨⟨P.isSection.smoothAt_indicator (ofRealCLM.contDiff.comp (hρ.1.comp (contDiff_const.sub contDiff_id))) h2 h3,
    (h2.image_of_continuousOn (P.isSection.continuousOn.mono h3)).of_isClosed_subset (isClosed_tsupport _) h4⟩,
    h4.trans (image_mono h3)⟩

theorem diff_kernel (hρ : IsKernel P.r ρ) (hx : x ∈ ball P.centre P.r) (q : M) (ξ : Fin d → ℂ) :
    diff (P.kernel ρ x) q ξ = -P.kernel (fderiv ℝ ρ · ξ) x q := by
  by_cases hq : q ∈ P.s '' P.base
  · have h := (smoothAt_const x).sub (smoothAt_proj (𝕜 := ℝ) (p := q))
    rw [diff_congr (g := fun q => (ρ (x - M.proj q) : ℂ))
      (eventually_of_mem (P.isSection.isOpen_image.mem_nhds hq) fun y hy => indicator_of_mem hy _),
      diff_ofReal _ (h.comp hρ.1.contDiffAt), diff_comp _ h (hρ.1.differentiable (by simp) _).hasFDerivAt,
      diff_sub _ (smoothAt_const x) smoothAt_proj, kernel, indicator_of_mem hq]
    simp
  · rw [diff_eq_zero_of_notMem fun h => hq ((isTest_kernel hρ hx).2 h), kernel, indicator_of_notMem hq]
    simp

theorem diff_mollify (hρ : IsKernel P.r ρ) (h : IsLocallyL2 f) (p : M) (ξ : Fin d → ℂ) :
    diff (fun q => P.mollify ρ f (M.proj q)) p ξ = fderiv ℝ (P.mollify ρ f) (M.proj p) ξ := by
  simp [diff_comp ξ smoothAt_proj ((contDiff_mollify hρ h).differentiable (by simp) _).hasFDerivAt]

theorem wirtinger_mollify (hρ : IsKernel P.r ρ) (h : IsLocallyL2 f) {p : M} (hp : M.proj p ∈ ball P.centre P.r)
    (ε : ℂ) (j : Fin d) : wirtinger ε j (fun q => P.mollify ρ f (M.proj q)) p =
      -∫ q, wirtinger ε j (P.kernel ρ (M.proj p)) q * f q := by
  have hi ξ := ((isTest_kernel hρ hp).1.diff_apply ξ).integrable_mul h
  simp only [wirtinger, diff_mollify hρ h, fderiv_mollify hρ h, mul_assoc, add_mul, integral_const_mul]
  rw [integral_add (hi _) ((hi _).const_mul ε), integral_const_mul]
  simp only [diff_kernel hρ hp, neg_mul, integral_neg, mollify_eq]
  ring

variable (P)

def bump (n : ℕ) : ContDiffBump (0 : Fin d → ℂ) :=
  have := P.pos
  ⟨P.r / (n + 1) / 2, P.r / (n + 1), by positivity, half_lt_self (by positivity)⟩

theorem tendsto_bump : Tendsto (fun n => (P.bump n).rOut) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem isKernel_bump (n : ℕ) : IsKernel P.r ((P.bump n).normed volume) :=
  ⟨(P.bump n).contDiff_normed, (P.bump n).tsupport_normed_eq.le.trans
    (closedBall_subset_closedBall (div_le_self P.pos.le (by simp)))⟩

def approx (f : M → ℂ) (n : ℕ) (q : M) : ℂ := P.mollify ((P.bump n).normed volume) f (M.proj q)

theorem smoothAt_approx (h : IsLocallyL2 f) (n : ℕ) (p : M) : SmoothAt ℝ (P.approx f n) p :=
  smoothAt_proj.comp (contDiff_mollify (P.isKernel_bump n) h).contDiffAt

theorem tendstoL2_approx (h : IsLocallyL2 f) : TendstoL2 (volume.restrict (P.s '' P.base)) (P.approx f) f := by
  refine ⟨fun n => P.memLp (isLocallyL2_of_continuous (continuous_of_smoothAt (P.smoothAt_approx h n))), P.memLp h,
    tendsto_nhds_bot_mono' (tendsto_eLpNorm_convolution_sub (P.memLp_read h) P.tendsto_bump) fun n => ?_⟩
  rw [← eLpNorm_read, read, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball]
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  simp only [Pi.sub_apply, approx, mollify, P.isSection.proj_eq y hy, read, indicator_of_mem hy]

theorem tendsto_integral {θ g : M → ℂ} {v : ℕ → M → ℂ} (hθ : IsTest θ) (hs : tsupport θ ⊆ P.s '' P.base)
    (h : IsLocallyL2 f) (hv : TendstoL2 (volume.restrict (P.s '' P.base)) v g) :
    Tendsto (fun n => ∫ q, θ q * P.approx f n q * conj (v n q)) atTop (𝓝 (∫ q, θ q * f q * conj (g q))) := by
  have (a b : M → ℂ) : ∫ q in P.s '' P.base, θ q * a q * b q = ∫ q, θ q * a q * b q :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hq (hs h)]
  simpa only [this] using (P.tendstoL2_approx h).integral_mul hv (hθ.continuous.memLp_of_hasCompactSupport hθ.2)

end Patch

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
