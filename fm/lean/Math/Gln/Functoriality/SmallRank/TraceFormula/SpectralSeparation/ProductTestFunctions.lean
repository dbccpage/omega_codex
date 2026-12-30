import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.TensorTestFunction
open LocalHarmonicAnalysis SimpleTraceFormulaKernel
section gen
variable {H G G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G'] (e : H ≃ₜ* G × G')
def tp (h : G → ℂ) (f : G' → ℂ) (x : H) : ℂ := h (e x).1 * f (e x).2
def j1 : G →* H := e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _)
def j2 : G' →* H := e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _)
theorem j1_cont : Continuous (j1 e) := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem j2_cont : Continuous (j2 e) := e.symm.continuous.comp (continuous_const.prodMk continuous_id)
theorem j_mul (a b) : j1 e a * j2 e b = e.symm (a, b) := by
  show e.symm (a, 1) * e.symm (1, b) = _
  rw [← map_mul]; simp
theorem e_j1 (a) : e (j1 e a) = (a, 1) := e.apply_symm_apply _
theorem e_j2 (b) : e (j2 e b) = (1, b) := e.apply_symm_apply _
theorem generates_factorInclusions : Gen2 (j1 e) (j2 e) := ⟨j1_cont e, j2_cont e, fun a b => by
  rw [j_mul]; show _ = e.symm (1, b) * e.symm (a, 1); rw [← map_mul]; simp,
  fun h => ⟨(e h).1, (e h).2, by rw [j_mul]; simp⟩⟩
def me : H ≃ᵐ G × G' := e.toHomeomorph.toMeasurableEquiv
theorem continuous_tensorTestFunction {h f} (ch : Continuous h) (cf : Continuous f) : Continuous (tp e h f) :=
  (ch.comp e.continuous.fst).mul (cf.comp e.continuous.snd)
theorem hasCompactSupport_tensorTestFunction {h f} (ch : HasCompactSupport h) (cf : HasCompactSupport f) : HasCompactSupport (tp e h f) := by
  refine HasCompactSupport.intro ((ch.prod cf).image e.symm.continuous) fun x hx => not_not.1 fun n => hx ?_
  exact ⟨e x, ⟨subset_tsupport _ (left_ne_zero_of_mul n), subset_tsupport _ (right_ne_zero_of_mul n)⟩, e.symm_apply_apply x⟩
theorem tp_left_translate (h f g) : (fun x => tp e h f ((j1 e g)⁻¹ * x)) = tp e (fun y => h (g⁻¹ * y)) f := by
  ext x; simp [tp, e_j1]
theorem adj_tp (h f) : adj (tp e h f) = tp e (adj h) (adj f) := by ext x; simp [tp, adj]
variable {μ : Measure H} [IsTwoSidedHaarMeasure μ] {m : Measure G} [IsTwoSidedHaarMeasure m] {m' : Measure G'} [IsTwoSidedHaarMeasure m']
theorem ex_prod (μ : Measure H) [IsTwoSidedHaarMeasure μ] (m : Measure G) [IsTwoSidedHaarMeasure m] (m' : Measure G') [IsTwoSidedHaarMeasure m'] :
    ∃ c : NNReal, c ≠ 0 ∧ μ.map e = m.prod (c • m') := by
  have : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  refine ⟨Measure.haarScalarFactor (μ.map e) (m.prod m'), (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne', ?_⟩
  rw [Measure.prod_smul_right]
  exact Measure.isMulLeftInvariant_eq_smul _ _
variable (hm : μ.map e = m.prod m')
include hm
theorem mp : MeasurePreserving (me e) μ (m.prod m') := ⟨(me e).measurable, hm⟩
theorem int_e {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : G × G' → X) :
    ∫ x, F (e x) ∂μ = ∫ y, F y ∂m.prod m' := (mp e hm).integral_comp' F
theorem integrable_tp {h f} (ih : Integrable h m) (jf : Integrable f m') : Integrable (tp e h f) μ :=
  (mp e hm).integrable_comp_of_integrable (ih.mul_prod jf)
theorem cv_tp_tp (h h' f f') : cv μ (tp e h f) (tp e h' f') = tp e (cv m h h') (cv m' f f') := by
  ext x
  rw [tp, cv, cv, cv, ← integral_prod_mul, ← int_e e hm]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [tp, map_mul, map_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]; ring
theorem integratedOperator_tensorTestFunction (π : UnitaryContinuousRep H) {h f} (ih : Integrable h m) (jf : Integrable f m') : Op π μ (tp e h f) =
    Op (π.comp (j1 e) (j1_cont e)) m h * Op (π.comp (j2 e) (j2_cont e)) m' f := by
  ext v
  have c : Continuous fun y : G × G' => π.ρ (e.symm y) v := (π.cont v).comp e.symm.continuous
  have i : Integrable (fun y : G × G' => (h y.1 * f y.2) • π.ρ (e.symm y) v) (m.prod m') :=
    ((ih.mul_prod jf).norm.mul_const ‖v‖).mono' ((ih.mul_prod jf).1.smul c.aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
  rw [Op_eq π (integrable_tp e hm ih jf), ContinuousLinearMap.mul_apply, Op_eq _ ih, Op_eq _ jf]
  have := int_e e hm fun y : G × G' => (h y.1 * f y.2) • π.ρ (e.symm y) v
  simp only [ContinuousMulEquiv.symm_apply_apply] at this
  rw [show (fun x => tp e h f x • π.ρ x v) = fun x => (h (e x).1 * f (e x).2) • π.ρ x v from rfl, this, integral_prod _ i]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have k := ((π.L (j1 e a)).integral_comp_comm ((π.comp (j2 e) (j2_cont e)).op_int jf v))
  show _ = h a • π.L (j1 e a) _
  rw [← k, ← integral_smul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [map_smul, π.L_apply, smul_smul, ← j_mul, π.mul]; rfl
omit hm
theorem adjoint_convolution₂ (a b : G → ℂ) : adj (cv m a b) = cv m (adj b) (adj a) := by
  ext x
  simp only [adj, cv, ← integral_conj, map_mul]
  rw [← integral_mul_left_eq_self _ x⁻¹]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [mul_comm]
theorem convolution_translate_left (a b : G → ℂ) (g) : (fun x => cv m a b (g⁻¹ * x)) = cv m (fun x => a (g⁻¹ * x)) b := by
  ext x
  simp only [cv]
  rw [← integral_mul_left_eq_self _ g⁻¹]
  simp [mul_assoc]
theorem adj_cont {a : G → ℂ} (c : Continuous a) : Continuous (adj a) := Complex.continuous_conj.comp (c.comp continuous_inv)
theorem adj_cs {a : G → ℂ} (c : HasCompactSupport a) : HasCompactSupport (adj a) :=
  HasCompactSupport.intro c.inv fun x hx => by
    rw [adj, image_eq_zero_of_notMem_tsupport (fun h => hx (Set.mem_inv.2 h)), map_zero]
def eJ (m : Measure G) (J : Subgroup G) (x : G) : ℂ := (m.real J : ℂ)⁻¹ * (J : Set G).indicator 1 x
variable {J : Subgroup G} (o : IsOpen (J : Set G)) (c : IsCompact (J : Set G))
include o c
theorem vol_ne : (m.real J : ℂ) ≠ 0 := by
  have := ENNReal.toReal_pos (o.measure_pos m ⟨1, J.one_mem⟩).ne' (c.measure_lt_top (μ := m)).ne
  exact_mod_cast this.ne'
theorem lcc_eJ : IsLocallyConstantCompactSupport₂ (eJ m J) := ⟨((IsLocallyConstant.iff_isOpen_fiber_apply).2 fun x => by
    by_cases h : x ∈ J
    · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      have hy' : y ∈ J := by
        by_contra n; simp [eJ, h, n, (vol_ne (m := m) o c).symm] at hy
      filter_upwards [o.mem_nhds hy'] with z hz
      simp [eJ, h, show z ∈ J from hz]
    · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      have hy' : y ∉ J := by
        intro n; simp [eJ, h, n, vol_ne (m := m) o c] at hy
      filter_upwards [(J.isClosed_of_isOpen o).isOpen_compl.mem_nhds hy'] with z hz
      simp [eJ, h, show z ∉ J from hz]),
  HasCompactSupport.intro c fun x hx => by simp [eJ, hx]⟩
theorem cv_eJ_eq_self_of_right_invariant {F : G → ℂ} (h : ∀ k ∈ J, ∀ x, F (x * k) = F x) : cv m F (eJ m J) = F := by
  ext x
  rw [cv, ← integral_mul_left_eq_self _ x]
  have : ∀ y, F (x * y) * eJ m J ((x * y)⁻¹ * x) = (J : Set G).indicator (fun _ => F x * (m.real J : ℂ)⁻¹) y := fun y => by
    by_cases hy : y ∈ J <;> simp [eJ, hy, h]
  simp only [this]
  rw [integral_indicator_const _ o.measurableSet, Complex.real_smul, mul_left_comm, mul_inv_cancel₀ (vol_ne o c), mul_one]
omit o c
theorem eJ_mul_right_of_mem (k) (hk : k ∈ J) (x) : eJ m J (x * k) = eJ m J x := by
  by_cases h : x ∈ J <;> simp [eJ, h, J.mul_mem_cancel_right hk]
theorem adjoint_subgroupIdempotent : adj (eJ m J) = eJ m J := by
  ext x; by_cases h : x ∈ J <;> simp [adj, eJ, h]
end gen
section gl
open AutomorphicRepresentationsGL (GA)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def T4 [LG (ArchimedeanGL₄ K n)] (m : Measure (ArchimedeanGL₄ K n)) (A : ArchimedeanGL₄ K n → ℂ) : Prop := ∃ a₁ b₁ b₂ a₂, SmI a₁ ∧ SmI a₂ ∧
  Continuous b₁ ∧ HasCompactSupport b₁ ∧ Continuous b₂ ∧ HasCompactSupport b₂ ∧ A = cv m (cv m a₁ b₁) (cv m b₂ a₂)
theorem continuous_hasCompactSupport_convolution {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (m : Measure G) [IsTwoSidedHaarMeasure m] {a b : G → ℂ}
    (ca : Continuous a) (sa : HasCompactSupport a) (cb : Continuous b) (sb : HasCompactSupport b) :
    Continuous (cv m a b) ∧ HasCompactSupport (cv m a b) := BruhatQuotientIntegral.continuous_hasCompactSupport_integral_mul (μ := m) ⟨ca, sa⟩ ⟨cb, sb⟩
variable [LG (ArchimedeanGL₄ K n)] {m : Measure (ArchimedeanGL₄ K n)} [IsTwoSidedHaarMeasure m] {A : ArchimedeanGL₄ K n → ℂ}
theorem T4.cc (sf : Soft K n) (h : T4 m A) : Continuous A ∧ HasCompactSupport A := by
  obtain ⟨a₁, b₁, b₂, a₂, h1, h2, c1, s1, c2, s2, rfl⟩ := h
  have x := continuous_hasCompactSupport_convolution m (sf.smoothInverse _ h1).1 h1.1 c1 s1
  have y := continuous_hasCompactSupport_convolution m c2 s2 (sf.smoothInverse _ h2).1 h2.1
  exact continuous_hasCompactSupport_convolution m x.1 x.2 y.1 y.2
theorem T4.left (sf : Soft K n) (h : T4 m A) (g) : T4 m fun x => A (g⁻¹ * x) := by
  obtain ⟨a₁, b₁, b₂, a₂, h1, h2, c1, s1, c2, s2, rfl⟩ := h
  exact ⟨_, b₁, b₂, a₂, (sf.smoothInverse _ h1).2.2 g⁻¹, h2, c1, s1, c2, s2, by rw [convolution_translate_left, convolution_translate_left]⟩
theorem adm_gl (sf : Soft K n) (smt : SmoothedCuspFormsBounded₂) (hn : 0 < n) {c : ℝ} (hc : 0 < c) [LG (GA K (Fin n))] [Countable (Gam K n c)]
    {μ : Measure (GA K (Fin n))} [IsTwoSidedHaarMeasure μ] {D} (hD : IsFundamentalDomain (Gam K n c) D μ) (h : T4 m A) {F : GF K n → ℂ}
    (hF : IsLocallyConstantCompactSupport₂ F) (cu : CuspFn (AdelicUnipotentRadicals K n) fun g => A g.1 * F g.2) : Adm (AdelicUnipotentRadicals K n) hD fun g => A g.1 * F g.2 := by
  have := sf.lgF
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (GF K n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  let e : GA K (Fin n) ≃ₜ* ArchimedeanGL₄ K n × GF K n := ContinuousMulEquiv.refl _
  obtain ⟨r, r0, hm⟩ := ex_prod e μ m m₀
  have : NeZero r := ⟨r0⟩
  obtain ⟨J, o, k, bi⟩ := (operatorDatum _ (r • m₀) sf.tdF).1 F hF
  have u := lcc_eJ (m := r • m₀) o k
  have fin := (sf.fd hn c hc μ inferInstance).2 D hD
  have ad := adm _ _ μ D (AdelicUnipotentRadicals K n) hD fin (sf.disc hn c hc)
  have cc := h.cc sf
  have c1 := continuous_tensorTestFunction e cc.1 hF.1.continuous
  have c2 := hasCompactSupport_tensorTestFunction e cc.2 hF.2
  have S : ∀ a b G', SmI a → Continuous b → HasCompactSupport b → IsLocallyConstantCompactSupport₂ G' → (∀ k ∈ J, ∀ x, G' (x * k) = G' x) →
      IsSmoothingFunction (AdelicUnipotentRadicals K n) hD (tp e (cv m a b) G') := fun a b G' ha cb sb l i => by
    rw [← cv_eJ_eq_self_of_right_invariant (m := r • m₀) o k i, ← cv_tp_tp e hm]
    exact ad.2.2.2.2.1 _ _ (continuous_tensorTestFunction e (sf.smoothInverse _ ha).1 l.1.continuous) (hasCompactSupport_tensorTestFunction e ha.1 l.2)
      (continuous_tensorTestFunction e cb u.1.continuous) (hasCompactSupport_tensorTestFunction e sb u.2) (smt K n c μ D hD hn hc a G' ha l)
  obtain ⟨a₁, b₁, b₂, a₂, h1, h2, d1, s1, d2, s2, rfl⟩ := h
  refine ⟨c1, (ad.1 _ c1 c2).1, ⟨1, fun _ => tp e (cv m a₁ b₁) F, fun _ => tp e (cv m b₂ a₂) (eJ (r • m₀) J),
    fun _ => ⟨S _ _ _ h1 d1 s1 hF fun k hk x => (bi k hk x).2, ?_⟩, .of_forall fun g => ?_⟩, (ad.1 _ c1 c2).2 sf.closed cu⟩
  · rw [adj_tp, adjoint_convolution₂, adjoint_subgroupIdempotent]
    exact S _ _ _ (sf.smoothInverse _ h2).2.1 (adj_cont d2) (adj_cs s2) u eJ_mul_right_of_mem
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [cv_tp_tp e hm, cv_eJ_eq_self_of_right_invariant o k fun k hk x => (bi k hk x).2]; rfl
theorem T4.ex (sf : Soft K n) (m : Measure (ArchimedeanGL₄ K n)) [IsTwoSidedHaarMeasure m] {a : ArchimedeanGL₄ K n → ℂ} (h : SmI a) :
    T4 m (cv m (adj (cv m a a)) (cv m a a)) := by
  have c := (sf.smoothInverse _ h).1
  exact ⟨adj a, adj a, a, a, (sf.smoothInverse _ h).2.1, h, adj_cont c, adj_cs h.1, c, h.1, by rw [adjoint_convolution₂]⟩
end gl
end SimpleTraceFormula.TensorTestFunction
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GodementJacquetIntegrability
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
theorem unfold {Γ : Subgroup H} [Countable Γ] {D Q : Set H} (μ : Measure H) [IsTwoSidedHaarMeasure μ]
    (hD : IsFundamentalDomain Γ D μ) (hQ : IsCompact Q) (hDQ : D ⊆ Q) (F : H → ℝ≥0∞) (hF : Measurable F)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hb : ∀ x ∈ Q, ∑' γ : Γ, F ((γ : H) * x) ≤ C) : ∫⁻ x, F x ∂μ < ⊤ := by
  have h1 : ∫⁻ x, F x ∂μ = ∑' γ : Γ, ∫⁻ x in D, F (γ • x) ∂μ := hD.lintegral_eq_tsum'' F
  have hm : ∀ γ : Γ, Measurable fun x => F (γ • x) := fun γ => hF.comp (measurable_const_smul γ)
  rw [h1, ← lintegral_tsum fun γ => (hm γ).aemeasurable]
  have h2 : ∫⁻ x in D, ∑' γ : Γ, F (γ • x) ∂μ ≤ ∫⁻ _ in Q, C ∂μ :=
    (lintegral_mono_set hDQ).trans (setLIntegral_mono measurable_const fun x hx => hb x hx)
  rw [setLIntegral_const] at h2
  exact h2.trans_lt (ENNReal.mul_lt_top hC.lt_top hQ.measure_lt_top)
variable {G K : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group K] [TopologicalSpace K]
  [MeasurableSpace K] [LG K] (e : H ≃ₜ* G × K)
theorem of_ext (μ : Measure H) [IsTwoSidedHaarMeasure μ] (m : Measure G) [IsTwoSidedHaarMeasure m] (m' : Measure K) [IsTwoSidedHaarMeasure m'] (F : G → ℝ≥0∞)
    (hF : Measurable F) {W : Set K} (hW : MeasurableSet W) (hp : m' W ≠ 0)
    (h : ∫⁻ z, F (e z).1 * W.indicator 1 (e z).2 ∂μ < ⊤) : ∫⁻ g, F g ∂m < ⊤ := by
  obtain ⟨c, c0, hm⟩ := TensorTestFunction.ex_prod e μ m m'
  have hme : Measurable e := e.continuous.measurable
  have hG : Measurable fun p : G × K => F p.1 * W.indicator 1 p.2 :=
    (hF.comp measurable_fst).mul ((measurable_one.indicator hW).comp measurable_snd)
  have e1 : ∫⁻ z, F (e z).1 * W.indicator 1 (e z).2 ∂μ = (∫⁻ g, F g ∂m) * (c • m') W := by
    have : ∫⁻ z, F (e z).1 * W.indicator 1 (e z).2 ∂μ = ∫⁻ p, F p.1 * W.indicator 1 p.2 ∂(μ.map e) :=
      (lintegral_map hG hme).symm
    rw [this, hm, lintegral_prod _ hG.aemeasurable]
    simp_rw [lintegral_const_mul _ (measurable_one.indicator hW), lintegral_indicator_one hW]
    rw [lintegral_mul_const _ hF]
  rw [e1] at h
  have p0 : (c • m') W ≠ 0 := by simpa [c0] using hp
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul p0] at h
  exact lt_irrefl _ h
end gen
end SimpleTraceFormula.GodementJacquetIntegrability
end
end
