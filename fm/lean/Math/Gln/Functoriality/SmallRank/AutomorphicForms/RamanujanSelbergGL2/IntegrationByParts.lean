import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
section
open MeasureTheory Filter Topology Set Function
open GT
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.FlowIntegrationByParts
section flow
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
  (ν : Measure Z) [IsFiniteMeasureOnCompacts ν] (τ : ℝ → Z → Z)
structure Flow : Prop where
  cont : Continuous fun p : ℝ × Z => τ p.1 p.2
  zero : ∀ z, τ 0 z = z
  add : ∀ s t z, τ (s + t) z = τ s (τ t z)
  pres : ∀ t, ν.map (τ t) = ν
variable {ν τ}
theorem integ {a b : Z → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (hb : Continuous b) :
    Integrable (fun z => a z * b z) ν :=
  (ha.mul hb).integrable_of_hasCompactSupport ca.mul_right
theorem flow_zero (h : Flow ν τ) {β D : Z → ℂ} (hβ : Continuous β) (hD : Continuous D)
    (cβ : HasCompactSupport β) (cD : HasCompactSupport D)
    (hd : ∀ z, HasDerivAt (fun t => β (τ t z)) (D z) 0) : ∫ z, D z ∂ν = 0 := by
  have ct : ∀ t, Continuous (τ t) := fun t => h.cont.comp (Continuous.prodMk_right t)
  have back : ∀ t z, τ (-t) (τ t z) = z := fun t z => by rw [← h.add, neg_add_cancel, h.zero]
  set K : Set Z := (fun p : ℝ × Z => τ (-p.1) p.2) '' (Icc (-1) 1 ×ˢ tsupport D) with hK
  have Kc : IsCompact K := (isCompact_Icc.prod cD).image
    (h.cont.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨M, hM⟩ := hD.bounded_above_of_compact_support cD
  have M0 : ∀ z, 0 ≤ M := fun z => (norm_nonneg _).trans (hM z)
  have dd : ∀ t z, HasDerivAt (fun s => β (τ s z)) (D (τ t z)) t := fun t z => by
    have h1 := hd (τ t z)
    rw [← sub_self t] at h1
    refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [← h.add, sub_add_cancel]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun t z => β (τ t z)) (F' := fun t z => D (τ t z)) (x₀ := (0 : ℝ)) (s := Ioo (-1) 1)
    (bound := K.indicator fun _ => M) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun t => (hβ.comp (ct t)).aestronglyMeasurable)
    (by simpa only [h.zero] using hβ.integrable_of_hasCompactSupport cβ)
    (hD.comp (ct 0)).aestronglyMeasurable
    (.of_forall fun z t ht => by
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz]; exact hM _
      · rw [indicator_of_notMem hz]
        by_cases e : τ t z ∈ tsupport D
        · exact absurd ⟨(t, τ t z), ⟨⟨ht.1.le, ht.2.le⟩, e⟩, back t z⟩ hz
        · simp [image_eq_zero_of_notMem_tsupport e])
    ((integrableOn_const (hs := Kc.measure_lt_top.ne)).integrable_indicator Kc.measurableSet)
    (.of_forall fun z t _ => dd t z)
  have e : (fun t => ∫ z, β (τ t z) ∂ν) = fun _ => ∫ z, β z ∂ν := funext fun t => by
    conv_rhs => rw [← h.pres t]
    exact (integral_map (ct t).aemeasurable hβ.aestronglyMeasurable).symm
  have d2 := key.2
  rw [e] at d2
  simpa [h.zero] using d2.unique (hasDerivAt_const _ _)
theorem ibp (h : Flow ν τ) {a a' b b' : Z → ℂ} (ha : Continuous a) (ha' : Continuous a') (hb : Continuous b)
    (hb' : Continuous b') (ca : HasCompactSupport a) (ca' : HasCompactSupport a')
    (da : ∀ z, HasDerivAt (fun t => a (τ t z)) (a' z) 0) (db : ∀ z, HasDerivAt (fun t => b (τ t z)) (b' z) 0) :
    ∫ z, a' z * b z ∂ν = -∫ z, a z * b' z ∂ν := by
  have := flow_zero (ν := ν) (β := fun z => a z * b z) (D := fun z => a' z * b z + a z * b' z) h (ha.mul hb)
    ((ha'.mul hb).add (ha.mul hb')) ca.mul_right (ca'.mul_right.add ca.mul_right) fun z => by
      simpa only [h.zero] using (da z).fun_mul (db z)
  rw [integral_add (integ ha' ca' hb) (integ ha ca hb')] at this
  exact eq_neg_of_add_eq_zero_left this
end flow
section grp
open AutomorphicRepresentationsGL
variable {𝕜 : Type} [RCLike 𝕜]
theorem cs_of {α : G2 𝕜 → ℂ} (ca : HasCompactSupport α) {D : G2 𝕜 → ℂ}
    (h : ∀ g, ∃ γ : ℝ → G2 𝕜, ContinuousAt γ 0 ∧ γ 0 = g ∧ D g = deriv (fun t => α (γ t)) 0) : HasCompactSupport D := by
  refine ca.mono' fun g hg => ?_
  by_contra hn
  obtain ⟨γ, c, e, d⟩ := h g
  refine hg ?_
  have : (fun t => α (γ t)) =ᶠ[𝓝 0] fun _ => 0 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (tsupport α)ᶜ :=
      c.eventually_mem ((isClosed_tsupport α).isOpen_compl.mem_nhds (e ▸ hn))
    exact this.mono fun t ht => image_eq_zero_of_notMem_tsupport ht
  rw [d, this.deriv_eq]; simp
theorem cs_LR {α : G2 𝕜 → ℂ} (ca : HasCompactSupport α) (X : M2 𝕜) : HasCompactSupport (LR X α) :=
  cs_of ca fun g => ⟨fun t => g * matrixExpGL X t, (continuous_const.mul (AutomorphicRepresentationsGL.Loc.continuous_expG X)).continuousAt, by simp [AutomorphicRepresentationsGL.Loc.expG_zero], rfl⟩
theorem hasCompactSupport_leftDeriv {α : G2 𝕜 → ℂ} (ca : HasCompactSupport α) (X : M2 𝕜) : HasCompactSupport (LL X α) :=
  cs_of ca fun g => ⟨fun t => matrixExpGL X t * g, ((AutomorphicRepresentationsGL.Loc.continuous_expG X).mul continuous_const).continuousAt, by simp [AutomorphicRepresentationsGL.Loc.expG_zero], rfl⟩
variable [MeasurableSpace (G2 𝕜)] [BorelSpace (G2 𝕜)] (ν : Measure (G2 𝕜)) [ν.IsHaarMeasure]
theorem flow_expG_mul_left (Z : M2 𝕜) : Flow ν fun t g => matrixExpGL Z t * g where
  cont := ((AutomorphicRepresentationsGL.Loc.continuous_expG Z).comp continuous_fst).mul continuous_snd
  zero g := by simp [AutomorphicRepresentationsGL.Loc.expG_zero]
  add s t g := by simp [AutomorphicRepresentationsGL.Loc.expG_add, mul_assoc]
  pres t := (measurePreserving_mul_left ν _).map_eq
theorem flowR [ν.IsMulRightInvariant] (Z : M2 𝕜) : Flow ν fun t g => g * matrixExpGL Z t where
  cont := continuous_snd.mul ((AutomorphicRepresentationsGL.Loc.continuous_expG Z).comp continuous_fst)
  zero g := by simp [AutomorphicRepresentationsGL.Loc.expG_zero]
  add s t g := by
    show g * matrixExpGL Z (s + t) = g * matrixExpGL Z t * matrixExpGL Z s
    rw [mul_assoc, ← AutomorphicRepresentationsGL.Loc.expG_add, add_comm]
  pres t := (measurePreserving_mul_right ν _).map_eq
end grp
end GT.FlowIntegrationByParts
end
end
section
open MeasureTheory Filter Topology Set Function ComplexConjugate
open GT AutomorphicRepresentationsGL
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.FlowIntegrationByParts
theorem cs_sum {Z ι : Type} [TopologicalSpace Z] [T2Space Z] [Fintype ι] {f : ι → Z → ℂ} (h : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport fun z => ∑ i, f i z := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion h) fun z hz => ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
theorem sum_int {Z ι : Type} [MeasurableSpace Z] {ν : Measure Z} [Fintype ι] (c : ι → ℂ) (lam : ℂ) {a : ι → Z → ℂ}
    {b : Z → ℂ} (ha : ∀ i, Integrable (a i) ν) (hb : Integrable b ν) :
    ∫ z, (∑ i, c i * a i z - lam * b z) ∂ν = ∑ i, c i * ∫ z, a i z ∂ν - lam * ∫ z, b z ∂ν := by
  rw [integral_sub (integrable_finsetSum _ fun i _ => (ha i).const_mul _) (hb.const_mul _),
    integral_finsetSum _ fun i _ => (ha i).const_mul _]
  simp only [integral_const_mul]
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace (G2 𝕜)] [BorelSpace (G2 𝕜)] {ν : Measure (G2 𝕜)} [ν.IsHaarMeasure]
theorem integral_lieDeriv_lieDeriv_mul [ν.IsMulRightInvariant] (hc : Calc) {α u : G2 𝕜 → ℂ} (hα : SmoothG α) (ca : HasCompactSupport α)
    (hu : Sm2 u) (X Y : M2 𝕜) : ∫ h, LR Y (LR X α) h * u h ∂ν = ∫ h, α h * LR X (LR Y u) h ∂ν := by
  obtain ⟨h1, h2, -⟩ := hc 𝕜
  obtain ⟨s1, -, c0, d1⟩ := h1 α X hα
  obtain ⟨s2, -, c1, d2⟩ := h1 _ Y s1
  obtain ⟨-, -, c2, -⟩ := h1 _ X s2
  obtain ⟨cu, cYu, cXYu, du⟩ := h2 u X Y hu
  rw [ibp (flowR ν Y) c1 c2 cu cYu (cs_LR ca X) (cs_LR (cs_LR ca X) Y) (fun g => (d2 g).2) (fun g => (du g).1),
    ibp (flowR ν X) c0 c1 cYu cXYu ca (cs_LR ca X) (fun g => (d1 g).2) (fun g => (du g).2), neg_neg]
theorem integral_leftLieDeriv_mul_eq (hc : Calc) {α b b' : G2 𝕜 → ℂ} (hα : SmoothG α) (ca : HasCompactSupport α) (Z : M2 𝕜)
    (cb : Continuous b) (cb' : Continuous b') (d : ∀ h, HasDerivAt (fun t : ℝ => b (matrixExpGL Z (-t) * h)) (b' h) 0) :
    ∫ h, LL Z α h * b h ∂ν = ∫ h, α h * b' h ∂ν := by
  obtain ⟨h1, -, -⟩ := hc 𝕜
  obtain ⟨-, s1, c0, d1⟩ := h1 α Z hα
  have cL := (h1 _ Z s1).2.2.1
  have db : ∀ h, HasDerivAt (fun t : ℝ => b (matrixExpGL Z t * h)) (-b' h) 0 := fun h => by
    have h0 : HasDerivAt (fun t : ℝ => b (matrixExpGL Z (-t) * h)) (b' h) (0 - 0) := by simpa using d h
    exact (h0.comp_const_sub 0 0).congr_of_eventuallyEq (.of_forall fun t => by simp)
  rw [ibp (flow_expG_mul_left ν Z) c0 cL cb cb'.neg ca (hasCompactSupport_leftDeriv ca Z) (fun g => (d1 g).1) db]
  simp [integral_neg]
theorem vanish {F : G2 𝕜 → ℂ} (hF : Continuous F)
    (h : ∀ α : G2 𝕜 → ℂ, SmoothG α → HasCompactSupport α → ∫ g, α g * F g ∂ν = 0) : F 1 = 0 := by
  by_contra h1
  set z := conj (F 1) with hz
  set V : Set (G2 𝕜) := {g | 0 < (z * F g).re} with hV
  have Vo : IsOpen V := isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul hF))
  have m1 : (0 : ℝ) < (z * F 1).re := by
    rw [hz, mul_comm, Complex.mul_conj]
    simpa using Complex.normSq_pos.2 h1
  have eo := LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG (𝕜 := 𝕜) (n := 2)
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (eo.isOpenMap V Vo) (LocalHarmonicAnalysis.Lr.A.eG 1) ⟨1, m1, rfl⟩
  let b : ContDiffBump (LocalHarmonicAnalysis.Lr.A.eG (1 : G2 𝕜)) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have sub : Metric.closedBall (LocalHarmonicAnalysis.Lr.A.eG (1 : G2 𝕜)) (r / 2) ⊆ LocalHarmonicAnalysis.Lr.A.eG '' V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr
  have cK : IsCompact (LocalHarmonicAnalysis.Lr.A.eG (𝕜 := 𝕜) (n := 2) ⁻¹' Metric.closedBall (LocalHarmonicAnalysis.Lr.A.eG 1) (r / 2)) :=
    (eo.isInducing.isCompact_preimage_iff (sub.trans (image_subset_range _ _))).2 (isCompact_closedBall _ _)
  have out : ∀ g, LocalHarmonicAnalysis.Lr.A.eG g ∉ Metric.closedBall (LocalHarmonicAnalysis.Lr.A.eG (1 : G2 𝕜)) (r / 2) → b (LocalHarmonicAnalysis.Lr.A.eG g) = 0 := fun g hg =>
    b.zero_of_le_dist (by simpa using (not_le.1 fun e => hg e).le)
  have cb : Continuous fun g : G2 𝕜 => b (LocalHarmonicAnalysis.Lr.A.eG g) := b.continuous.comp eo.continuous
  have sα : HasCompactSupport fun g : G2 𝕜 => b (LocalHarmonicAnalysis.Lr.A.eG g) :=
    HasCompactSupport.of_support_subset_isCompact cK fun g hg => by_contra fun e => hg (out g e)
  have tα : HasCompactSupport fun g : G2 𝕜 => ((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ) :=
    sα.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have e0 := h (fun g => ((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ)) ⟨fun x => ((b x : ℝ) : ℂ),
    (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffOn, fun g => rfl⟩ tα
  have i0 : Integrable (fun g => z * (((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ) * F g)) ν :=
    (integ (Complex.continuous_ofReal.comp cb) tα hF).const_mul z
  have e1 : ∫ g, (z * (((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ) * F g)).re ∂ν = 0 := by
    have := Complex.reCLM.integral_comp_comm i0
    rw [integral_const_mul, e0] at this
    simpa using this
  have e2 : ∀ g, (z * (((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ) * F g)).re = b (LocalHarmonicAnalysis.Lr.A.eG g) * (z * F g).re := fun g => by
    rw [mul_left_comm, Complex.re_ofReal_mul]
  simp only [e2] at e1
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := ν) (x := (1 : G2 𝕜))
    (f := fun g => b (LocalHarmonicAnalysis.Lr.A.eG g) * (z * F g).re) (cb.mul (Complex.continuous_re.comp (continuous_const.mul hF)))
    sα.mul_right (fun g => ?_) ?_).ne' e1
  · by_cases hg : g ∈ V
    · exact mul_nonneg (b.nonneg' _) hg.le
    · have : b (LocalHarmonicAnalysis.Lr.A.eG g) = 0 := out g fun e => by
        obtain ⟨g', m, e'⟩ := sub e
        exact hg (eo.injective e' ▸ m)
      simp [this]
  · exact mul_ne_zero (b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)).ne' m1.ne'
end GT.FlowIntegrationByParts
end
end
section
open MeasureTheory Filter Topology Set Function ComplexConjugate
open GT AutomorphicRepresentationsGL
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
open scoped LocalHarmonicAnalysis.Lr in
theorem weak : Weak := by
  intro hc 𝕜 _ ι _ c X Y lam U V d C f hA hU hC hd hW
  have H := hc 𝕜
  let ν : Measure (G2 𝕜) := LocalHarmonicAnalysis.Lr.A.νG (n := 2) Measure.addHaar
  have sm : ∀ {α : G2 𝕜 → ℂ} (X), SmoothG α → SmoothG (LR X α) := fun X h => (H.1 _ X h).1
  have sL : ∀ {α : G2 𝕜 → ℂ} (X), SmoothG α → SmoothG (LL X α) := fun X h => (H.1 _ X h).2.1
  have ct : ∀ {α : G2 𝕜 → ℂ}, SmoothG α → Continuous α := fun h => (H.1 _ 0 h).2.2.1
  refine sub_eq_zero.1 (FlowIntegrationByParts.vanish (ν := ν) (F := fun h => ∑ i, c i * C (d (Y i) (d (X i) f)) h - lam * C f h)
    ((continuous_finset_sum _ fun i _ => continuous_const.mul (hC _)).sub (continuous_const.mul (hC _))) fun α hα ca => ?_)
  have sB : ∀ i, SmoothG (LR (Y i) (LR (X i) α)) := fun i => sm _ (sm _ hα)
  have cB : ∀ i, HasCompactSupport (LR (Y i) (LR (X i) α)) := fun i => FlowIntegrationByParts.cs_LR (FlowIntegrationByParts.cs_LR ca _) _
  have cα := ct hα
  set α' : G2 𝕜 → ℂ := fun h => ∑ i, c i * LR (Y i) (LR (X i) α) h - lam * α h with hα'
  have c1 : Continuous α' := (continuous_finset_sum _ fun i _ => continuous_const.mul (ct (sB i))).sub
    (continuous_const.mul cα)
  have c2 : HasCompactSupport α' := (FlowIntegrationByParts.cs_sum fun i => (cB i).mul_left).sub ca.mul_left
  have o1 : ∀ u ∈ U, ∫ h, α' h * u h ∂ν = 0 := fun u hu => by
    obtain ⟨su, eig⟩ := hU u hu
    obtain ⟨cu, -, -, -⟩ := H.2.1 u 0 0 su
    have cW : ∀ i, Continuous (LR (X i) (LR (Y i) u)) := fun i => (H.2.1 u (X i) (Y i) su).2.2.1
    have e1 : (fun h => α' h * u h) = fun h => ∑ i, c i * (LR (Y i) (LR (X i) α) h * u h) - lam * (α h * u h) :=
      funext fun h => by simp only [hα', sub_mul, Finset.sum_mul, mul_assoc]
    rw [e1, FlowIntegrationByParts.sum_int c lam (fun i => FlowIntegrationByParts.integ (ct (sB i)) (cB i) cu) (FlowIntegrationByParts.integ cα ca cu)]
    simp only [FlowIntegrationByParts.integral_lieDeriv_lieDeriv_mul hc hα ca su]
    rw [← FlowIntegrationByParts.sum_int c lam (fun i => FlowIntegrationByParts.integ cα ca (cW i)) (FlowIntegrationByParts.integ cα ca cu)]
    have : (fun h => ∑ i, c i * (α h * LR (X i) (LR (Y i) u) h) - lam * (α h * u h)) = fun _ => 0 := funext fun h => by
      have := eig h
      simp only [mul_left_comm _ (α h), ← Finset.mul_sum, this, sub_self]
    simp only [this, integral_zero]
  have o2 := hW ν α' c1 c2 o1
  have cL : ∀ i, HasCompactSupport (LL (X i) (LL (Y i) α)) := fun i => FlowIntegrationByParts.hasCompactSupport_leftDeriv (FlowIntegrationByParts.hasCompactSupport_leftDeriv ca _) _
  have e1 : (fun h => α' h * C f h) = fun h => ∑ i, c i * (LL (X i) (LL (Y i) α) h * C f h) - lam * (α h * C f h) :=
    funext fun h => by
      simp only [hα', H.2.2 ι c X Y α hA hα h, sub_mul, Finset.sum_mul, mul_assoc]
  rw [e1, FlowIntegrationByParts.sum_int c lam (fun i => FlowIntegrationByParts.integ (ct (sL _ (sL _ hα))) (cL i) (hC f)) (FlowIntegrationByParts.integ cα ca (hC f))] at o2
  simp only [fun i => FlowIntegrationByParts.integral_leftLieDeriv_mul_eq (ν := ν) hc (sL (Y i) hα) (FlowIntegrationByParts.hasCompactSupport_leftDeriv ca _) (X i) (hC f) (hC _) (hd f (X i)),
    fun i => FlowIntegrationByParts.integral_leftLieDeriv_mul_eq (ν := ν) hc hα ca (Y i) (hC _) (hC _) (hd (d (X i) f) (Y i))] at o2
  rw [← FlowIntegrationByParts.sum_int c lam (fun i => FlowIntegrationByParts.integ cα ca (hC _)) (FlowIntegrationByParts.integ cα ca (hC f))] at o2
  rw [← o2]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [mul_sub, Finset.mul_sum, mul_left_comm (α h)]
theorem FlowIntegrationByParts.lr_eq {𝕜 H : Type} [RCLike 𝕜] [Group H] (j : G2 𝕜 →* H) (g : H) (Z : M2 𝕜) (ψ : H → ℂ) :
    LR Z (fun h => ψ (g * j h)) = fun h => lie j Z ψ (g * j h) := by
  funext h
  show deriv (fun t => ψ (g * j (h * matrixExpGL Z t))) 0 = deriv (fun t => ψ (g * j h * j (ex Z t))) 0
  simp only [map_mul, mul_assoc]
  rfl
theorem pass : Pass := by
  intro hW hc K _ _ φ π B 𝕜 _ j P T ι _ c X Y lam hS cj hP hT hA h2 hD f hf
  have hb : ∀ f ∈ P, T f ∈ π.1 := fun f hf => (hT f hf).1
  let d : M2 𝕜 → ↥P → ↥P := fun Z f => ⟨LR Z f.1, (hP f.1 f.2).2.2.2 Z⟩
  let C : ↥P → G2 𝕜 → ℂ := fun f h => B (SymplecticTransfer.rt (j h) φ) (T f.1)
  have eo := LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG (𝕜 := 𝕜) (n := 2)
  have : SecondCountableTopology (G2 𝕜) := eo.isInducing.secondCountableTopology
  have : LocallyCompactSpace (G2 𝕜) := eo.locallyCompactSpace
  have key := hW hc 𝕜 ι c X Y lam {u | ∃ g, u = fun h => φ (g * j h)} ↥P d C ⟨f, hf⟩ hA
    (by
      rintro u ⟨g, rfl⟩
      refine ⟨h2 g, fun h => ?_⟩
      have e : ∀ i, LR (X i) (LR (Y i) fun h => φ (g * j h)) = fun h => lie j (X i) (lie j (Y i) φ) (g * j h) := fun i => by
        rw [FlowIntegrationByParts.lr_eq j g (Y i) φ, FlowIntegrationByParts.lr_eq j g (X i) (lie j (Y i) φ)]
      simp only [e]
      exact hD (g * j h))
    (fun f => (hS.cont _ (hb _ f.2)).comp cj)
    (fun f Z h => by
      refine (hS.der 𝕜 j P T cj hP hT f.1 f.2 Z (j h)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      have e : SymplecticTransfer.rt (j (matrixExpGL Z t)) (SymplecticTransfer.rt (j (matrixExpGL Z (-t) * h)) φ) = SymplecticTransfer.rt (j h) φ := by
        funext g
        show φ (g * j (matrixExpGL Z t) * j (matrixExpGL Z (-t) * h)) = φ (g * j h)
        rw [mul_assoc, ← map_mul, ← mul_assoc (matrixExpGL Z t), ← AutomorphicRepresentationsGL.Loc.expG_add, add_neg_cancel, AutomorphicRepresentationsGL.Loc.expG_zero, one_mul]
      show B (SymplecticTransfer.rt (j (matrixExpGL Z (-t) * h)) φ) (T f.1) = _
      rw [← e]
      exact (hS.inv _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)) _ (hb _ f.2)).symm)
    (by
      intro _ _ ν _ α ca cs ho
      exact hS.fubini₂ (G2 𝕜) ν α j (ca.integrable_of_hasCompactSupport cs) cj (fun g => ho _ ⟨g, rfl⟩) _ (hb _ hf))
  have r1 : SymplecticTransfer.rt (1 : AdelicGLTwo₄ K) φ = φ := by funext g; simp [SymplecticTransfer.rt]
  simp only [C, d, map_one, r1] at key
  rw [map_sum, map_sum, ← key]
  simp
end GT
end
end
