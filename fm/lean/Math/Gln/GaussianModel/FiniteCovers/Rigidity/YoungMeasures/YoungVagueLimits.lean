import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

namespace FiniteCoverTheory.Rigid.Measures
open Filter Topology MeasureTheory ProbabilityTheory Set CompactlySupported
open scoped NNReal ENNReal

variable {X Y : Type} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]

omit [ProperSpace X] in
theorem exists_dense {K : Set X} (k : IsCompact K) : ∃ S : Set C_c(X, ℝ), S.Countable ∧
    ∀ g : C_c(X, ℝ), tsupport g ⊆ K → ∀ ε > 0, ∃ f ∈ S, ∀ x, ‖g x - f x‖ ≤ K.indicator (fun _ => ε) x := by
  have := isCompact_iff_compactSpace.1 k
  let j (g : C_c(X, ℝ)) : C(K, ℝ) := g.1.restrict K
  obtain ⟨S, c, s, d⟩ := TopologicalSpace.exists_countable_dense_subset (j '' {g | tsupport g ⊆ K})
  choose! f z e using show ∀ a ∈ S, ∃ f : C_c(X, ℝ), tsupport f ⊆ K ∧ j f = a from s
  refine ⟨_, c.image f, fun g h ε p => ?_⟩
  obtain ⟨a, m, l⟩ := Metric.mem_closure_iff.1 (d ⟨g, h, rfl⟩) ε p
  refine ⟨_, mem_image_of_mem _ m, fun x => ?_⟩
  by_cases n : x ∈ K
  · rw [← e a m] at l
    rw [indicator_of_mem n]
    exact (ContinuousMap.dist_apply_le_dist (f := j g) (g := j (f a)) ⟨x, n⟩).trans l.le
  · simp [n, image_eq_zero_of_notMem_tsupport (notMem_subset h n), image_eq_zero_of_notMem_tsupport (notMem_subset (z a m) n)]

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

def TendstoVaguely (μ : ℕ → Measure X) (l : Filter ℕ) (ρ : Measure X) : Prop := ∀ f : C_c(X, ℝ), Tendsto (fun j => ∫ x, f x ∂μ j) l (𝓝 (∫ x, f x ∂ρ))

theorem integral_le {α : Type} [MeasurableSpace α] {μ : Measure α} {K : Set α} {f : α → ℝ} {a : ℝ} (m : MeasurableSet K) (t : μ K ≠ ∞)
    (h : ∀ x, ‖f x‖ ≤ K.indicator (fun _ => a) x) : ‖∫ x, f x ∂μ‖ ≤ μ.real K * a :=
  (norm_integral_le_of_norm_le ((integrableOn_const t).integrable_indicator m) (.of_forall h)).trans (integral_indicator_const _ m).le

theorem exists_tendstoVaguely {μ : ℕ → Measure X} (b : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ j, μ j K ≤ C) :
    ∃ (e : ℕ → ℕ) (ρ : Measure X), StrictMono e ∧ ρ.Regular ∧ TendstoVaguely (μ ∘ e) atTop ρ := by
  choose! C b using b
  have fin (j) : IsFiniteMeasureOnCompacts (μ j) := ⟨fun K k => (b K k j).trans_lt ENNReal.coe_lt_top⟩
  have le {K} (k : IsCompact K) {f : X → ℝ} {a} (p : 0 < a) (h : ∀ x, ‖f x‖ ≤ K.indicator (fun _ => a) x) (j) : ‖∫ x, f x ∂μ j‖ ≤ C K * a :=
    (integral_le k.measurableSet k.measure_ne_top h).trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_coe_of_le_coe (b K k j)) p.le)
  have lim (g : C_c(X, ℝ)) : ∃ a, Tendsto (fun j => ∫ x, g x ∂μ j) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 a) := by
    obtain ⟨M, p, l⟩ := (g.hasCompactSupport.isCompact_range g.continuous).isBounded.exists_pos_norm_le
    refine ((isCompact_closedBall (0 : ℝ) (C (tsupport g) * M)).ultrafilter_le_nhds' ((Ultrafilter.of atTop).map _) ?_).imp fun _ => And.right
    refine univ_mem' (f := (Ultrafilter.of (atTop : Filter ℕ)).1) fun j => mem_closedBall_zero_iff.2 (le g.hasCompactSupport p (fun x => ?_) j)
    by_cases n : x ∈ tsupport g
    · simpa [n] using l _ ⟨x, rfl⟩
    · simp [n, image_eq_zero_of_notMem_tsupport n]
  choose Λ t using lim
  let Λ' : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := Λ
      map_add' f g := tendsto_nhds_unique (t _) (((t f).add (t g)).congr fun j => (integral_add f.integrable g.integrable).symm)
      map_smul' a g := tendsto_nhds_unique (t _) (by simpa [integral_const_mul] using (t g).const_mul a)
      monotone' f g l := le_of_tendsto_of_tendsto' (t f) (t g) fun i => integral_mono f.integrable g.integrable l }
  have K := CompactExhaustion.choice X
  choose S c d using fun n => exists_dense (K.isCompact n)
  have := fun n => (c n).to_subtype
  obtain ⟨e, s, u⟩ := ((tendsto_pi_nhds.2 fun x : Σ n, S n => t x.2).mapClusterPt.mono (Ultrafilter.of_le _)).tendsto_subseq
  refine ⟨e, RealRMK.rieszMeasure Λ', s, inferInstance, fun g => ?_⟩
  rw [RealRMK.integral_rieszMeasure, Metric.tendsto_nhds]
  intro ε p
  obtain ⟨n, h⟩ := K.exists_superset_of_isCompact g.hasCompactSupport
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt (a := ε / 3) (by positivity) (C (K n))
  obtain ⟨f, m, near⟩ := d n g h δ q
  have a (j) : dist (∫ x, g x ∂μ j) (∫ x, f x ∂μ j) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub g.integrable f.integrable]
    exact (le (K.isCompact n) q near j).trans l.le
  have : dist (Λ' g) (Λ f) ≤ _ := le_of_tendsto' ((t g).dist (t f)) a
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 u ⟨n, f, m⟩) (ε / 3) (by positivity)] with j (w : dist (∫ x, f x ∂μ (e j)) (Λ f) < _)
  change dist (∫ x, g x ∂μ (e j)) _ < _
  linarith [dist_triangle4 (∫ x, g x ∂μ (e j)) (∫ x, f x ∂μ (e j)) (Λ f) (Λ' g), a (e j), dist_comm (Λ f) (Λ' g)]

theorem TendstoVaguely.null {μ : ℕ → Measure X} {ρ : Measure X} [ρ.Regular] (h : TendstoVaguely μ atTop ρ) {U} (o : IsOpen U) (t : Tendsto (μ · U) atTop (𝓝 0)) :
    ρ U = 0 := by
  simp only [o.measure_eq_iSup_isCompact ρ, ENNReal.iSup_eq_zero]
  intro K s k
  obtain ⟨f, one, c, u, b⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k o s
  refine nonpos_iff_eq_zero.1 (((f.continuous.integrable_of_hasCompactSupport c).measure_le_integral (.of_forall fun x => (b x).1)
    fun x m => (one m).ge).trans (le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal (h ⟨f, c⟩)) t fun j => ?_))
  exact integral_le_measure (fun x _ => (b x).2) fun x n => (image_eq_zero_of_notMem_tsupport (notMem_subset u n)).le

omit [MetricSpace X] [ProperSpace X] [BorelSpace X] in
theorem exists_kernel [Nonempty Y] (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] : ∃ ν : Kernel X Y, IsMarkovKernel ν ∧ ρ.fst ⊗ₘ ν = ρ := by
  obtain ⟨w, p, m, l⟩ := exists_pos_lintegral_lt_of_sigmaFinite ρ.fst one_ne_zero
  have fst {σ : Measure (X × Y)} {f : X → ℝ≥0∞} (h : Measurable f) : ∫⁻ x, f x ∂σ.fst = ∫⁻ x, f x.1 ∂σ := lintegral_map h measurable_fst
  rw [fst (by fun_prop)] at l
  let σ := ρ.withDensity (w ·.1)
  have : IsFiniteMeasure σ := isFiniteMeasure_withDensity l.ne_top
  refine ⟨σ.condKernel, inferInstance, Measure.ext_of_lintegral _ fun f h => ?_⟩
  have c {f : X × Y → ℝ≥0∞} (h : Measurable f) : ∫⁻ x, f x ∂ρ = ∫⁻ x, (w x.1 : ℝ≥0∞)⁻¹ * f x ∂σ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    exact lintegral_congr fun x => (ENNReal.mul_inv_cancel_left (ENNReal.coe_ne_zero.2 (p _).ne') (by simp)).symm
  have k := h.lintegral_kernel_prod_right' (κ := σ.condKernel)
  conv_rhs => rw [c h, ← σ.disintegrate σ.condKernel, Measure.lintegral_compProd (by fun_prop)]
  simp only [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 (p _).ne'))]
  rw [Measure.lintegral_compProd h, fst k, fst (σ := σ) (by fun_prop)]
  exact c (k.comp measurable_fst)

theorem exists_young [Nonempty Y] {μ : ℕ → Measure (X × Y)} {m : Measure X} [m.Regular]
    (b : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ j, μ j (Prod.fst ⁻¹' K) ≤ C)
    (t : ∀ κ : C_c(X, ℝ), Tendsto (fun j => ∫ p, κ p.1 ∂μ j) atTop (𝓝 (∫ x, κ x ∂m)))
    (tight : ∀ K, IsCompact K → ∃ A, IsCompact A ∧ Tendsto (μ · (K ×ˢ Aᶜ)) atTop (𝓝 0)) :
    ∃ (e : ℕ → ℕ) (ν : Kernel X Y), StrictMono e ∧ IsMarkovKernel ν ∧ (∀ K, IsCompact K → ∃ A, IsCompact A ∧ ∀ᵐ x ∂m, x ∈ K → (ν x).support ⊆ A) ∧
      ∀ (κ : C_c(X, ℝ)) (H : X × Y → ℝ), Continuous H → (∀ p, H p ∈ Icc 0 1) →
        Tendsto (fun j => ∫ p, κ p.1 * H p ∂μ (e j)) atTop (𝓝 (∫ x, κ x * ∫ y, H (x, y) ∂ν x ∂m)) := by
  obtain ⟨e, ρ, s, _, v⟩ := exists_tendstoVaguely (μ := μ) fun K k =>
    (b _ (k.image continuous_fst)).imp fun C h j => (measure_mono (subset_preimage_image ..)).trans (h j)
  replace b {K} (k : IsCompact K) (j) : μ j (Prod.fst ⁻¹' K) ≠ ∞ := let ⟨_, h⟩ := b K k; ne_top_of_le_ne_top ENNReal.coe_ne_top (h j)
  replace tight {K} (k : IsCompact K) : ∃ A, IsCompact A ∧ Tendsto (fun j => μ (e j) (K ×ˢ Aᶜ)) atTop (𝓝 0) ∧ ρ (K ×ˢ Aᶜ) = 0 := by
    obtain ⟨K', k', l⟩ := exists_compact_superset k
    obtain ⟨A, a, t⟩ := tight K' k'
    have sub {U} (l : U ⊆ K') : Tendsto (fun j => μ (e j) (U ×ˢ Aᶜ)) atTop (𝓝 0) :=
      tendsto_nhds_bot_mono' (t.comp s.tendsto_atTop) fun j => measure_mono (prod_mono_left l)
    exact ⟨A, a, sub (l.trans interior_subset), measure_mono_null (prod_mono_left l)
      (v.null (isOpen_interior.prod a.isClosed.isOpen_compl) (sub interior_subset))⟩
  have fin {σ : Measure (X × Y)} (h : ∀ K, IsCompact K → σ (Prod.fst ⁻¹' K) ≠ ∞) : IsFiniteMeasureOnCompacts σ.fst :=
    ⟨fun K k => Measure.fst_apply (ρ := σ) k.measurableSet ▸ (h K k).lt_top⟩
  have := fun j => fin fun K k => b k j
  have := fin (σ := ρ) fun K k => by
    obtain ⟨A, a, -, z⟩ := tight k
    exact measure_ne_top_of_subset (s := K ×ˢ A ∪ K ×ˢ Aᶜ) (by simp [← prod_union, prod_univ]) (measure_union_ne_top (k.prod a).measure_ne_top (by simp [z]))
  have int (σ : Measure (X × Y)) [IsFiniteMeasureOnCompacts σ.fst] (κ : C_c(X, ℝ)) {H : X × Y → ℝ} (c : Continuous H) (h : ∀ p, H p ∈ Icc 0 1) :
      Integrable (fun p => κ p.1 * H p) σ :=
    ((κ.integrable (μ := σ.fst)).comp_measurable measurable_fst).mul_bdd c.aestronglyMeasurable
      (.of_forall fun p => (abs_of_nonneg (h p).1).trans_le (h p).2)
  have main (κ : C_c(X, ℝ)) (H : X × Y → ℝ) (c : Continuous H) (h : ∀ p, H p ∈ Icc 0 1) :
      Tendsto (fun j => ∫ p, κ p.1 * H p ∂μ (e j)) atTop (𝓝 (∫ p, κ p.1 * H p ∂ρ)) := by
    obtain ⟨A, a, t, z⟩ := tight κ.hasCompactSupport
    obtain ⟨M, l⟩ := κ.hasCompactSupport.exists_bound_of_continuous κ.continuous
    obtain ⟨χ, one, k, -, u⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen a isOpen_univ (subset_univ _)
    have eq (p) (n : p ∉ tsupport κ ×ˢ Aᶜ) : κ p.1 * (H p * χ p.2) = κ p.1 * H p := by
      obtain n | n := not_and_or.1 n
      · simp [image_eq_zero_of_notMem_tsupport n]
      · simp [one (not_not.1 n)]
    rw [← integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 z).mono eq)]
    refine (v ⟨⟨fun p => κ p.1 * (H p * χ p.2), by fun_prop⟩, .intro (IsCompact.prod κ.hasCompactSupport k) fun p n => ?_⟩).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (by simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).mul_const M))
    · obtain n | n := not_and_or.1 n <;> simp [image_eq_zero_of_notMem_tsupport n]
    change ‖∫ p, κ p.1 * (H p * χ p.2) ∂μ (e j) - _‖ ≤ _
    rw [← integral_sub (int _ κ (by fun_prop) fun p => unitInterval.mul_mem (h p) (u _)) (int _ κ c h)]
    refine integral_le (isClosed_closure.measurableSet.prod a.measurableSet.compl)
      (measure_ne_top_of_subset (prod_subset_preimage_fst ..) (b κ.hasCompactSupport _)) fun p => le_indicator_apply (fun _ => ?_) fun n => by simp [eq p n]
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.dist_le_of_mem_Icc_01 (unitInterval.mul_mem (h p) (u _)) (h p))).trans (l _)
  obtain rfl : ρ.fst = m := Measure.ext_of_integral_eq_on_compactlySupported fun κ =>
    (integral_map measurable_fst.aemeasurable κ.continuous.aestronglyMeasurable).trans <|
      tendsto_nhds_unique (by simpa [Function.comp_def] using main κ 1 continuous_const (by simp)) ((t κ).comp s.tendsto_atTop)
  obtain ⟨ν, n, eq⟩ := exists_kernel ρ
  refine ⟨e, ν, s, n, fun K k => ?_, fun κ H c h => ?_⟩
  · obtain ⟨A, a, -, z⟩ := tight k
    rw [← eq] at z
    exact ⟨A, a, (Measure.ae_ae_of_ae_compProd (measure_eq_zero_iff_ae_notMem.1 z)).mono fun x h m =>
      Measure.support_subset_of_isClosed a.isClosed (h.mono fun y n => not_not.1 fun k => n ⟨m, k⟩)⟩
  · have := Measure.integral_compProd (μ := ρ.fst) (κ := ν) (f := fun p => κ p.1 * H p) (by rw [eq]; exact int ρ κ c h)
    simp only [eq, integral_const_mul] at this
    exact this ▸ main κ H c h

end FiniteCoverTheory.Rigid.Measures
