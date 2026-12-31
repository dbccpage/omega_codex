import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.BasicEstimate
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Weyl

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory Complex ComplexConjugate

variable {d : ℕ} {M N : RiemannDomain d}

theorem exists_subdomain {U : Set M} (hU : IsOpen U) :
    ∃ (N : RiemannDomain d) (π : N → M), IsMorphism π ∧ IsOpenEmbedding π ∧ range π = U :=
  ⟨⟨U, M.proj ∘ Subtype.val, M.isLocalHomeomorph.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩, Subtype.val,
    ⟨continuous_subtype_val, fun _ => rfl⟩, hU.isOpenEmbedding_subtypeVal, Subtype.range_coe⟩

theorem IsMorphism.measurePreserving_range {π : N → M} (h : IsMorphism π) (he : IsOpenEmbedding π) :
    MeasurePreserving π volume (volume.restrict (range π)) := by
  refine ⟨h.1.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply h.1.measurable hA, Measure.restrict_apply hA, volume_apply (h.1.measurable hA),
    volume_apply (hA.inter he.isOpen_range.measurableSet)]
  refine lintegral_congr fun x => ?_
  rw [← Measure.count_injective_image he.injective]
  congr 1 with p
  have := h.2
  grind

theorem IsMorphism.wirtinger_eq {π : N → M} (h : IsMorphism π) (f : M → ℂ) (ε : ℂ) (j : Fin d) (p : N) :
    wirtinger ε j (fun q => f (π q)) p = wirtinger ε j f (π p) := by simp only [wirtinger, h.diff_eq f]

theorem IsMorphism.delBar_eq {π : N → M} (h : IsMorphism π) (f : M → ℂ) (p : N) (ξ : Fin d → ℂ) :
    delBar (fun q => f (π q)) p ξ = delBar f (π p) ξ := by simp only [delBar, h.diff_eq f]

theorem IsMorphism.levi_eq {π : N → M} (h : IsMorphism π) (φ : M → ℝ) (p : N) (ξ : Fin d → ℂ) :
    levi (fun q => φ (π q)) p ξ = levi φ (π p) ξ := by
  simp only [levi, h.diff_eq φ, h.diff_eq (diff φ · ξ), h.diff_eq (diff φ · (I • ξ))]

theorem IsMorphism.isTest {π : N → M} (h : IsMorphism π) (he : IsOpenEmbedding π) {f : M → ℂ} (hf : IsTest f)
    (hs : tsupport f ⊆ range π) : IsTest fun p => f (π p) :=
  ⟨fun _ => h.smoothAt_iff.2 (hf.1 _),
    .intro (he.isInducing.isCompact_preimage' hf.2 hs) fun _ hp => image_eq_zero_of_notMem_tsupport (f := f) hp⟩

theorem RiemannDomain.IsPseudoconvex.exists_barrier (hM : M.IsPseudoconvex) {K : Set M} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ (N : RiemannDomain d) (π : N → M) (ψ : N → ℝ), IsMorphism π ∧ IsOpenEmbedding π ∧ K ⊆ range π ∧
      (∃ K', IsCompact K' ∧ range π ⊆ K') ∧ IsBarrier ψ ∧ ∀ p, π p ∈ K → ψ p ≤ ε := by
  obtain ⟨ρ, hρ, hc, hle⟩ : ∃ ρ : M → ℝ, (∀ p, 0 ≤ ρ p ∧ SmoothPshAt ρ p) ∧ (∀ c, IsCompact {p | ρ p ≤ c}) ∧
      ∀ p ∈ K, ρ p ≤ 1 - Real.exp (-ε) := by
    obtain ⟨ρ, hρ, hc⟩ := hM
    obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (continuous_of_smoothAt fun p => (hρ p).2.1).continuousOn
    obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt (a := 1 - Real.exp (-ε)) (by simpa) b
    exact ⟨fun p => δ * ρ p, fun p => ⟨mul_nonneg hδ.le (hρ p).1, (hρ p).2.const_mul hδ.le⟩,
      fun c => by simpa only [le_div_iff₀' hδ] using hc (c / δ), fun p hp => by nlinarith [le_of_abs_le (hb p hp)]⟩
  obtain ⟨N, π, h, he, hr⟩ :=
    exists_subdomain (isOpen_lt (continuous_of_smoothAt fun p => (hρ p).2.1) (continuous_const (y := 1)))
  have h1 p : ρ (π p) < 1 := hr.le (mem_range_self p)
  have h2 p := sub_pos.2 (h1 p)
  have h3 p c : -Real.log (1 - ρ (π p)) ≤ c ↔ ρ (π p) ≤ 1 - Real.exp (-c) := by
    rw [neg_le, Real.le_log_iff_exp_le (h2 p), le_sub_comm]
  have h4 c : {p | ρ p ≤ 1 - Real.exp c} ⊆ range π := fun p hp => hr.ge (hp.out.trans_lt (sub_lt_self _ c.exp_pos))
  have hs p := h.smoothPshAt (hρ (π p)).2
  have hG p : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => -Real.log (1 - t)) (ρ (π p)) :=
    ((contDiffAt_const.sub contDiffAt_id).log (h2 p).ne').neg
  have hG' : deriv (fun t => -Real.log (1 - t)) = fun t => (1 - t)⁻¹ := by simp [deriv_comp_const_sub Real.log]
  have hd p := ((hG p).differentiableAt (by simp)).hasDerivAt
  rw [hG'] at hd
  have hψ p := (hs p).1.comp (hG p)
  refine ⟨N, π, fun p => -Real.log (1 - ρ (π p)), h, he, fun p hp => h4 _ (hle p hp),
    ⟨_, hc 1, range_subset_iff.2 fun p => (h1 p).le⟩,
    ⟨hψ, fun p => neg_nonneg.2 (Real.log_nonpos (h2 p).le (sub_le_self _ (hρ _).1)), fun c => ?_, fun p ξ => ?_, fun j => ?_⟩,
    fun p hp => (h3 _ _).2 (hle _ hp)⟩
  · simp only [h3]
    exact he.isInducing.isCompact_preimage' (hc _) (h4 _)
  · rw [levi_comp' (hs p).1 (hG p), delReal_comp (hs p).1 (hd p), hG', deriv_comp_const_sub (·⁻¹), deriv_inv, norm_mul,
      norm_real]
    simpa [mul_pow] using mul_nonneg (inv_pos.2 (h2 p)).le ((hs p).2 ξ)
  · obtain ⟨c, hb⟩ := (hc 1).exists_bound_of_continuousOn
      (continuous_of_smoothAt fun p => (hρ p).2.1.ofReal.wirtinger (ε := -I) (j := j)).continuousOn
    refine ⟨c, fun p => le_of_eq_of_le (congrArg _ ?_) (hb _ (h1 p).le)⟩
    simp only [wirtinger, diff_ofReal _ (hψ p), diff_ofReal _ (hρ _).2.1, diff_comp_real _ (hs p).1 (hd p), h.diff_eq ρ,
      neg_neg, Real.exp_log (h2 p), ofReal_mul, ofReal_inv]
    have := ofReal_ne_zero.2 (h2 p).ne'
    generalize 1 - ρ (π p) = η at *
    field_simp

section
variable {π : N → M} (h : IsMorphism π) (he : IsOpenEmbedding π) {G : M → ℝ} {f : M → ℂ}
include h he

theorem IsMorphism.integrable_comp (hG : Integrable G) : Integrable fun p => G (π p) :=
  (h.measurePreserving_range he).integrable_comp_of_integrable hG.restrict

theorem IsMorphism.integral_le {G' : N → ℝ} (hG : Integrable G) (h0 : ∀ p, 0 ≤ G p) (h1 : ∀ p, 0 ≤ G' p)
    (h2 : ∀ p, G' p ≤ G (π p)) : ∫ p, G' p ≤ ∫ p, G p :=
  (integral_mono_of_nonneg (ae_of_all _ h1) (h.integrable_comp he hG) (ae_of_all _ h2)).trans <|
    ((h.measurePreserving_range he).integral_comp he.measurableEmbedding G).trans_le
      (setIntegral_le_integral hG (ae_of_all _ h0))

theorem IsMorphism.integral_comp (hf : tsupport f ⊆ range π) : ∫ p, f (π p) = ∫ p, f p :=
  ((h.measurePreserving_range he).integral_comp he.measurableEmbedding f).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hp => image_eq_zero_of_notMem_tsupport fun h => hp (hf h))

theorem IsMorphism.memLp_comp {K : Set M} (hK : IsCompact K) (hr : range π ⊆ K) (hf : Continuous f) :
    MemLp (fun p => f (π p)) 2 :=
  ((isLocallyL2_of_continuous hf K hK).mono_measure (Measure.restrict_mono_set _ hr)).comp_measurePreserving
    (h.measurePreserving_range he)

end

theorem IsDivergence.exists_compact {f : M → ℂ} (hf : IsDivergence f) : ∃ K, IsCompact K ∧ tsupport f ⊆ K ∧
    ∀ (N : RiemannDomain d) (π : N → M), IsMorphism π → IsOpenEmbedding π → K ⊆ range π → IsDivergence fun p => f (π p) := by
  have ht := hf.isTest
  obtain ⟨γ, hγ, e⟩ := hf
  refine ⟨tsupport f ∪ ⋃ j, tsupport (γ j), .union ht.2 (isCompact_iUnion fun j => (hγ j).2), subset_union_left,
    fun N π h he hK => ⟨fun j p => γ j (π p), fun j => h.isTest he (hγ j) (iUnion_subset_iff.1 (union_subset_iff.1 hK).2 j), ?_⟩⟩
  rw [e]
  exact funext fun p => Finset.sum_congr rfl fun j _ => (h.wirtinger_eq (γ j) I j p).symm

theorem RiemannDomain.IsPseudoconvex.dual_estimate (hM : M.IsPseudoconvex) {φ a : M → ℝ} {v f : M → ℂ}
    (hφ : ∀ p, SmoothPshAt φ p) (hv : ∀ p, SmoothAt ℝ v p) (ha : ∀ p, 0 ≤ a p)
    (hi : Integrable fun p => a p / Real.exp (φ p)) (hb : ∀ p ξ, ‖delBar v p ξ‖ ^ 2 ≤ a p * levi φ p ξ)
    (hf : IsDivergence f) :
    -(2 * (∫ p, f p * v p).re) ≤ (∫ p, a p / Real.exp (φ p)) + ∫ p, ‖f p‖ ^ 2 * Real.exp (φ p) := by
  have cφ := continuous_of_smoothAt fun p => (hφ p).1
  have cf := hf.isTest.continuous
  have cv j : Continuous (wirtinger I j v) := continuous_of_smoothAt fun p => (hv p).wirtinger
  have hF : Integrable fun p => ‖f p‖ ^ 2 * Real.exp (φ p) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hf.isTest.2.mono fun p hp h => hp (by simp [h]))
  have hlim (A B : ℝ) : Tendsto (fun ε => A + (1 + 4 * ε) * (B * Real.exp ε)) (𝓝[>] 0) (𝓝 (A + B)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine ge_of_tendsto (hlim _ _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨K, hK, hfK, h1⟩ := hf.exists_compact
  obtain ⟨N, π, ψ, h, he, hK, ⟨K', hK', hr⟩, hψ, hle⟩ := hM.exists_barrier hK (mul_pos hε hε)
  have h2 j := h.memLp_comp he hK' hr (f := fun p => wirtinger I j v p * Real.exp (-φ p / 2)) (by fun_prop)
  simp only [← h.wirtinger_eq v] at h2
  have h3 := hψ.dual_estimate (φ := fun p => φ (π p)) (v := fun p => v (π p)) (a := fun p => a (π p))
    (fun p => h.smoothPshAt (hφ _)) (fun p => h.smoothAt_iff.2 (hv _)) (fun p => ha _) (h.integrable_comp he hi :)
    (fun p ξ => by rw [h.delBar_eq v, h.levi_eq φ]; exact hb (π p) ξ) h2 (h1 N π h he hK) (inv_pos.2 hε)
  rw [div_inv_eq_mul, h.integral_comp he (f := fun p => f p * v p) (tsupport_mul_subset_left.trans (hfK.trans hK))] at h3
  rw [← integral_mul_const]
  have h0 p := div_nonneg (ha p) (Real.exp_nonneg (φ p))
  refine h3.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact h.integral_le he hi h0 (fun p => h0 (π p)) fun _ => le_rfl
  refine h.integral_le he (hF.mul_const ε.exp) (fun p => by positivity) (fun p => by positivity) fun p => ?_
  by_cases hp : f (π p) = 0
  · simp [hp]
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add le_rfl
    ((inv_mul_le_iff₀ hε).2 (hle p (hfK (subset_tsupport f hp)))))) (sq_nonneg _)

theorem exists_inner_eq {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : V →ₗ[ℂ] H) (l : V →ₗ[ℂ] ℂ) {A : ℝ} (h : ∀ x, -(2 * (l x).re) ≤ A + ‖T x‖ ^ 2) :
    ∃ w : H, ‖w‖ ^ 2 ≤ A ∧ ∀ x, l x = inner ℂ w (T x) := by
  have hA : 0 ≤ A := by simpa using h 0
  have hb x : ‖l x‖ ≤ √A * ‖T x‖ := by
    obtain ⟨c, hc, e⟩ := exists_norm_eq_mul_self (l x)
    have := discrim_le_zero (a := ‖T x‖ ^ 2) (b := 2 * ‖l x‖) (c := A) fun t => by
      have := h ((t : ℂ) • c • x)
      simp only [map_smul, smul_eq_mul, ← e, norm_smul, hc, re_ofReal_mul, ofReal_re, norm_real, mul_pow,
        Real.norm_eq_abs, sq_abs] at this
      linarith
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt hA]
    unfold discrim at this
    linarith
  have e x := l.compLeftInverse_apply_of_bdd T ⟨_, hb⟩ x _ rfl
  obtain ⟨L, h1, h2⟩ := exists_extension_norm_eq _ (l.compLeftInverse T)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm L, ?_, fun x => by rw [InnerProductSpace.toDual_symm_apply, ← e, ← h1]⟩
  rw [← Real.le_sqrt (norm_nonneg _) hA, LinearIsometryEquiv.norm_map, h2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  rintro ⟨_, x, rfl⟩
  exact (congrArg _ (e x)).trans_le (hb x)

variable (M) in
def divergences : Submodule ℂ (M → ℂ) where
  carrier := {f | IsDivergence f}
  zero_mem' := ⟨_, fun _ => isTest_zero, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨γ, h, rfl⟩ ⟨γ', h', rfl⟩
    exact ⟨_, fun j => (h j).add (h' j), by ext p; simp [wirtinger_add ((h _).1 p) ((h' _).1 p), Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨γ, h, rfl⟩
    exact ⟨_, fun j => (h j).mul fun _ => smoothAt_const c, by
      ext p; simp [wirtinger_mul ((h _).1 p) (smoothAt_const c), Finset.mul_sum]⟩

theorem IsTest.isDivergence {θ : M → ℂ} (h : IsTest θ) (j : Fin d) : IsDivergence (wirtinger I j θ) :=
  ⟨fun k p => θ p * if k = j then 1 else 0, fun _ => h.mul fun _ => smoothAt_const _, by
    simp only [wirtinger_mul (h.1 _) (smoothAt_const _)]
    simp⟩

theorem norm_sq_eq_integral (w : Lp ℂ 2 (volume : Measure M)) : ‖w‖ ^ 2 = ∫ p, ‖w p‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, L2.inner_def]

theorem hormander_estimate (hM : M.IsPseudoconvex) {φ a : M → ℝ} {v : M → ℂ} (hφ : ∀ p, SmoothPshAt φ p)
    (hv : ∀ p, SmoothAt ℝ v p) (ha : ∀ p, 0 ≤ a p) (hi : Integrable fun p => a p / Real.exp (φ p))
    (hb : ∀ p ξ, ‖delBar v p ξ‖ ^ 2 ≤ a p * levi φ p ξ) :
    ∃ h : M → ℂ, (∀ p, SmoothAt ℂ h p) ∧ Integrable (fun p => ‖v p - h p‖ ^ 2 / Real.exp (φ p)) ∧
      ∫ p, ‖v p - h p‖ ^ 2 / Real.exp (φ p) ≤ ∫ p, a p / Real.exp (φ p) := by
  obtain ⟨E, hE, hE'⟩ : ∃ E : M → ℂ, (∀ p, SmoothAt ℝ E p) ∧ ∀ p, ‖E p‖ ^ 2 = Real.exp (φ p) :=
    ⟨_, fun p => ((hφ p).1.div (smoothAt_const 2) two_ne_zero).exp.ofReal, fun p => by
      rw [Complex.norm_of_nonneg (Real.exp_nonneg _), sq, ← Real.exp_add, add_halves]⟩
  have ht (f : divergences M) := IsDivergence.isTest f.2
  have hm f := ((ht f).mul hE).memLp
  let T : divergences M →ₗ[ℂ] Lp ℂ 2 (volume : Measure M) :=
    { toFun f := (hm f).toLp
      map_add' f g := MemLp.toLp_congr _ ((hm f).add (hm g)) (ae_of_all _ fun p => add_mul ..)
      map_smul' c f := MemLp.toLp_congr _ ((hm f).const_smul c) (ae_of_all _ fun p => mul_assoc ..) }
  let l : divergences M →ₗ[ℂ] ℂ :=
    { toFun f := ∫ p, f.1 p * v p
      map_add' f g := by simpa [add_mul] using integral_add ((ht f).mul hv).integrable ((ht g).mul hv).integrable
      map_smul' c f := by simp [mul_assoc, integral_const_mul] }
  have hT f : ∀ᵐ p, T f p = f.1 p * E p := (hm f).coeFn_toLp
  obtain ⟨w, hw, e⟩ := exists_inner_eq T l (A := ∫ p, a p / Real.exp (φ p)) fun f => by
    refine (hM.dual_estimate hφ hv ha hi hb f.2).trans_eq (congrArg _ ?_)
    rw [norm_sq_eq_integral]
    exact integral_congr_ae ((hT f).mono fun p hp => by simp [hp, mul_pow, hE'])
  have h1 := (isLocallyL2_of_memLp (Lp.memLp w)).star.continuous_mul (continuous_of_smoothAt hE)
  have h2 := isLocallyL2_of_continuous (continuous_of_smoothAt hv)
  obtain ⟨h, hh, he⟩ := IsWeaklyHolomorphic.exists_holomorphic ⟨h2.sub h1, fun θ j h => by
    simp only [mul_sub]
    rw [integral_sub ((h.wirtinger I j).integrable_mul h2) ((h.wirtinger I j).integrable_mul h1), sub_eq_zero]
    exact (e ⟨_, h.isDivergence j⟩).trans
      (integral_congr_ae ((hT ⟨_, h.isDivergence j⟩).mono fun p hp => by simp [hp, mul_assoc]))⟩
  have : (fun p => ‖w p‖ ^ 2) =ᵐ[volume] fun p => ‖v p - h p‖ ^ 2 / Real.exp (φ p) :=
    he.mono fun p hp => by simp [← hp, mul_pow, hE']
  exact ⟨h, hh, ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)).congr this,
    by rwa [← integral_congr_ae this, ← norm_sq_eq_integral]⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
