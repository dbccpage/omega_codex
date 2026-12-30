import Mathlib
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SmoothL2Approximation

theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem sq_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem half_mul_half (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num

theorem weighted_cauchy_schwarz_lintegral {α : Type} [MeasurableSpace α] {ν : Measure α} {b F : α → ℝ≥0∞} (hb : AEMeasurable b ν)
    (hF : AEMeasurable F ν) : (∫⁻ a, b a * F a ∂ν) ^ 2 ≤ (∫⁻ a, b a ∂ν) * ∫⁻ a, b a * F a ^ 2 ∂ν := by
  have h : ∫⁻ a, b a ^ (1 / 2 : ℝ) * (b a * F a ^ 2) ^ (1 / 2 : ℝ) ∂ν ≤
      (∫⁻ a, b a ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ a, b a * F a ^ 2 ∂ν) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_mul_norm_pow_le (μ := ν) hb (hb.mul (hF.pow_const 2)) (p := 1 / 2) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ a, b a ^ (1 / 2 : ℝ) * (b a * F a ^ 2) ^ (1 / 2 : ℝ) = b a * F a := fun a => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_half, ← mul_assoc, half_mul_half]
  rw [lintegral_congr e] at h
  calc (∫⁻ a, b a * F a ∂ν) ^ 2 ≤ ((∫⁻ a, b a ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ a, b a * F a ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ bot_le h 2
    _ = _ := by rw [mul_pow, half_sq, half_sq]

theorem en2 (x : ℂ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem kin (μ : Measure G) [SFinite μ] (D : Set G) {β : G → ℂ} {F : G → G → ℂ} (hβ : Continuous β)
    (hF : Continuous (Function.uncurry F)) :
    ∫⁻ g in D, ‖∫ h, β h * F g h ∂μ‖ₑ ^ 2 ∂μ ≤
      (∫⁻ h, ‖β h‖ₑ ∂μ) * ∫⁻ h, ‖β h‖ₑ * ∫⁻ g in D, ‖F g h‖ₑ ^ 2 ∂μ ∂μ := by
  have m1 : Measurable (Function.uncurry fun g h => ‖β h‖ₑ * ‖F g h‖ₑ ^ 2) :=
    (hβ.comp continuous_snd).enorm.measurable.mul (hF.enorm.measurable.pow_const 2)
  calc ∫⁻ g in D, ‖∫ h, β h * F g h ∂μ‖ₑ ^ 2 ∂μ ≤ ∫⁻ g in D, (∫⁻ h, ‖β h‖ₑ * ‖F g h‖ₑ ∂μ) ^ 2 ∂μ := by
        refine lintegral_mono fun g => pow_le_pow_left₀ bot_le ?_ 2
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        simp_rw [enorm_mul]
    _ ≤ ∫⁻ g in D, (∫⁻ h, ‖β h‖ₑ ∂μ) * ∫⁻ h, ‖β h‖ₑ * ‖F g h‖ₑ ^ 2 ∂μ ∂μ := by
        refine lintegral_mono fun g => weighted_cauchy_schwarz_lintegral hβ.enorm.measurable.aemeasurable ?_
        exact (hF.comp (Continuous.prodMk continuous_const continuous_id)).enorm.measurable.aemeasurable
    _ = (∫⁻ h, ‖β h‖ₑ ∂μ) * ∫⁻ g in D, ∫⁻ h, ‖β h‖ₑ * ‖F g h‖ₑ ^ 2 ∂μ ∂μ :=
        lintegral_const_mul _ m1.lintegral_prod_right
    _ = (∫⁻ h, ‖β h‖ₑ ∂μ) * ∫⁻ h, ∫⁻ g in D, ‖β h‖ₑ * ‖F g h‖ₑ ^ 2 ∂μ ∂μ := by
        rw [lintegral_lintegral_swap m1.aemeasurable]
    _ = _ := by
        congr 1
        refine lintegral_congr fun h => ?_
        exact lintegral_const_mul' _ _ enorm_ne_top

theorem unif {X : Type} [PseudoMetricSpace X] {w : G → X} (hw : Continuous w) {K : Set G} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ h in 𝓝 (1 : G), ∀ g ∈ K, dist (w (g * h)) (w g) < δ := by
  refine hK.eventually_forall_of_forall_eventually fun g _ => ?_
  have hc : Continuous fun z : G × G => dist (w (z.2 * z.1)) (w z.2) :=
    (hw.comp (continuous_snd.mul continuous_fst)).dist (hw.comp continuous_snd)
  have h0 : dist (w (((1 : G), g).2 * ((1 : G), g).1)) (w ((1 : G), g).2) < δ := by simpa using hδ
  exact (hc.continuousAt (x := ((1 : G), g))).eventually (Iio_mem_nhds h0)

variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ]
  {D : Set G}

theorem iso (hD : IsFundamentalDomain Γ D μ) {w : G → ℂ} (hinv : ∀ (a : Γ) g, w (a * g) = w g) (h : G) :
    ∫⁻ g in D, ‖w (g * h)‖ₑ ^ 2 ∂μ = ∫⁻ g in D, ‖w g‖ₑ ^ 2 ∂μ := by
  have hT : MeasurePreserving (fun g : G => g * h) μ μ := measurePreserving_mul_right μ h
  have hE : MeasurableEmbedding (fun g : G => g * h) := (MeasurableEquiv.mulRight h).measurableEmbedding
  have e1 := hT.setLIntegral_comp_preimage_emb hE (fun g => ‖w g‖ₑ ^ 2) ((fun g : G => g * h⁻¹) ⁻¹' D)
  have e2 : (fun g : G => g * h) ⁻¹' ((fun g : G => g * h⁻¹) ⁻¹' D) = D := by
    ext g; simp
  rw [e2] at e1
  rw [e1]
  have hs : IsFundamentalDomain Γ ((fun g : G => g * h⁻¹) ⁻¹' D) μ :=
    hD.preimage_of_equiv (measurePreserving_mul_right μ h⁻¹).quasiMeasurePreserving Function.bijective_id
      fun a x => by simp [Subgroup.smul_def, mul_assoc]
  refine hs.setLIntegral_eq hD _ fun a x => ?_
  simp only [Subgroup.smul_def, smul_eq_mul, hinv]


theorem sc (hD : IsFundamentalDomain Γ D μ) {w : G → ℂ} (hw : Continuous w) (hinv : ∀ (a : Γ) g, w (a * g) = w g)
    (hL : ∫⁻ g in D, ‖w g‖ₑ ^ 2 ∂μ ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (1 : G), ∫⁻ g in D, ‖w (g * h) - w g‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ε := by
  set ν := μ.restrict D with hν
  set W := ∫⁻ g in D, ‖w g‖ₑ ^ 2 ∂μ with hW
  obtain ⟨K, hK, hb⟩ : ∃ K : Set G, IsCompact K ∧ ∫⁻ g in Kᶜ, ‖w g‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (ε / 8) := by
    let ρ := ν.withDensity fun g => ‖w g‖ₑ ^ 2
    have hρ : ∀ s, MeasurableSet s → ρ s = ∫⁻ g in s, ‖w g‖ₑ ^ 2 ∂ν := fun s hs => withDensity_apply _ hs
    have ht := tendsto_measure_iInter_atTop (μ := ρ) (s := fun n => (compactCovering G n)ᶜ)
      (fun n => (isCompact_compactCovering G n).isClosed.measurableSet.compl.nullMeasurableSet)
      (fun m n hmn => compl_subset_compl.2 (compactCovering_subset G hmn)) ⟨0, by
        rw [hρ _ (isCompact_compactCovering G 0).isClosed.measurableSet.compl]
        exact ne_top_of_le_ne_top hL (setLIntegral_le_lintegral _ _)⟩
    have e0 : (⋂ n, (compactCovering G n)ᶜ) = ∅ := by
      rw [← compl_iUnion, iUnion_compactCovering, compl_univ]
    rw [e0, measure_empty] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by linarith : 0 < ε / 8)))).exists
    refine ⟨compactCovering G n, isCompact_compactCovering G n, ?_⟩
    rw [← hρ _ (isCompact_compactCovering G n).isClosed.measurableSet.compl]
    exact hn.le
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  set M' := max M 0
  have hM' : ∀ g ∈ K, ‖w g‖ ≤ M' := fun g hg => (hM g hg).trans (le_max_left _ _)
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hKf : μ K ≠ ∞ := hK.measure_lt_top.ne
  set m := (μ K).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmK : μ K = ENNReal.ofReal m := (ENNReal.ofReal_toReal hKf).symm
  set δ := min 1 (ε / (2 * (m + 1) * (4 * M' + 8)))
  have hpos : 0 < 2 * (m + 1) * (4 * M' + 8) := by positivity
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hpos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (2 * (m + 1) * (4 * M' + 8)) ≤ ε := by
    have := min_le_right 1 (ε / (2 * (m + 1) * (4 * M' + 8)))
    rwa [le_div_iff₀ hpos] at this
  set c := 2 * δ * (M' + δ) + δ ^ 2
  have hc0 : 0 ≤ c := by positivity
  have hfin : δ ^ 2 * m + 2 * (c * m) ≤ ε / 2 := by
    have e1 : δ ^ 2 * m + 2 * (c * m) = m * (δ * (7 * δ + 4 * M')) := by ring
    have e2 : δ * (7 * δ + 4 * M') ≤ δ * (4 * M' + 8) := by nlinarith
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left e2 hm0]
  have hc : c = 2 * δ * (M' + δ) + δ ^ 2 := rfl
  clear_value c δ m M'
  filter_upwards [unif hw hK hδ0] with h hh
  have mf0 : Measurable fun g => ‖w g‖ₑ ^ 2 := hw.enorm.measurable.pow_const 2
  have hw2 : Continuous fun g => w (g * h) := hw.comp (continuous_id.mul continuous_const)
  have mf2 : Measurable fun g => ‖w (g * h)‖ₑ ^ 2 := hw2.enorm.measurable.pow_const 2
  have pc : ∀ g ∈ K, ‖w g‖ₑ ^ 2 ≤ ‖w (g * h)‖ₑ ^ 2 + ENNReal.ofReal c := by
    intro g hg
    have d1 := hh g hg
    rw [dist_eq_norm] at d1
    have n1 : ‖w g‖ ≤ ‖w (g * h)‖ + δ := by
      have := norm_sub_norm_le (w g) (w (g * h)); rw [norm_sub_rev] at this; linarith
    have n2 : ‖w (g * h)‖ ≤ M' + δ := by
      have := norm_sub_norm_le (w (g * h)) (w g); linarith [hM' g hg]
    rw [en2, en2, ← ENNReal.ofReal_add (by positivity) hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    have h4 := mul_le_mul_of_nonneg_left n2 (by linarith : 0 ≤ 2 * δ)
    rw [hc]
    nlinarith
  have iK : ∫⁻ g in K, ‖w g‖ₑ ^ 2 ∂ν ≤ ∫⁻ g in K, ‖w (g * h)‖ₑ ^ 2 ∂ν + ENNReal.ofReal c * μ K := by
    calc ∫⁻ g in K, ‖w g‖ₑ ^ 2 ∂ν ≤ ∫⁻ g in K, (‖w (g * h)‖ₑ ^ 2 + ENNReal.ofReal c) ∂ν :=
          setLIntegral_mono (mf2.add measurable_const) pc
      _ = ∫⁻ g in K, ‖w (g * h)‖ₑ ^ 2 ∂ν + ENNReal.ofReal c * ν K := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ _ := by
          gcongr
          exact Measure.restrict_le_self
  have hiso : ∫⁻ g, ‖w (g * h)‖ₑ ^ 2 ∂ν = W := iso μ hD hinv h
  have s0 := lintegral_add_compl (μ := ν) (fun g => ‖w g‖ₑ ^ 2) hKm
  have s2 := lintegral_add_compl (μ := ν) (fun g => ‖w (g * h)‖ₑ ^ 2) hKm
  have fK2 : ∫⁻ g in K, ‖w (g * h)‖ₑ ^ 2 ∂ν ≠ ∞ :=
    ne_top_of_le_ne_top (hiso ▸ hL) (setLIntegral_le_lintegral _ _)
  have off2 : ∫⁻ g in Kᶜ, ‖w (g * h)‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal c * μ K + ∫⁻ g in Kᶜ, ‖w g‖ₑ ^ 2 ∂ν := by
    refine ENNReal.le_of_add_le_add_left fK2 ?_
    have s0' : ∫⁻ g in K, ‖w g‖ₑ ^ 2 ∂ν + ∫⁻ g in Kᶜ, ‖w g‖ₑ ^ 2 ∂ν = W := s0
    rw [s2, hiso, ← s0']
    calc ∫⁻ g in K, ‖w g‖ₑ ^ 2 ∂ν + ∫⁻ g in Kᶜ, ‖w g‖ₑ ^ 2 ∂ν ≤
        (∫⁻ g in K, ‖w (g * h)‖ₑ ^ 2 ∂ν + ENNReal.ofReal c * μ K) + ∫⁻ g in Kᶜ, ‖w g‖ₑ ^ 2 ∂ν := by gcongr
      _ = _ := by ring
  have mf1 : Measurable fun g => ‖w (g * h) - w g‖ₑ ^ 2 := (hw2.sub hw).enorm.measurable.pow_const 2
  have on1 : ∫⁻ g in K, ‖w (g * h) - w g‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (δ ^ 2) * μ K := by
    calc ∫⁻ g in K, ‖w (g * h) - w g‖ₑ ^ 2 ∂ν ≤ ∫⁻ g in K, ENNReal.ofReal (δ ^ 2) ∂ν := by
          refine setLIntegral_mono measurable_const fun g hg => ?_
          have d1 := hh g hg
          rw [dist_eq_norm] at d1
          rw [en2]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) d1.le 2)
      _ = ENNReal.ofReal (δ ^ 2) * ν K := setLIntegral_const _ _
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  have off1 : ∫⁻ g in Kᶜ, ‖w (g * h) - w g‖ₑ ^ 2 ∂ν ≤
      2 * ∫⁻ g in Kᶜ, ‖w (g * h)‖ₑ ^ 2 ∂ν + 2 * ∫⁻ g in Kᶜ, ‖w g‖ₑ ^ 2 ∂ν := by
    calc ∫⁻ g in Kᶜ, ‖w (g * h) - w g‖ₑ ^ 2 ∂ν ≤
        ∫⁻ g in Kᶜ, (2 * ‖w (g * h)‖ₑ ^ 2 + 2 * ‖w g‖ₑ ^ 2) ∂ν := by
          refine lintegral_mono fun g => ?_
          rw [en2, en2, en2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ‖w (g * h) - w g‖ ^ 2 ≤ (‖w (g * h)‖ + ‖w g‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
          nlinarith [sq_nonneg (‖w (g * h)‖ - ‖w g‖)]
      _ = _ := by
          rw [lintegral_add_left (mf2.const_mul 2), lintegral_const_mul _ mf2, lintegral_const_mul _ mf0]
  have tot := lintegral_add_compl (μ := ν) (fun g => ‖w (g * h) - w g‖ₑ ^ 2) hKm
  show ∫⁻ g, ‖w (g * h) - w g‖ₑ ^ 2 ∂ν ≤ _
  rw [← tot]
  calc _ ≤ ENNReal.ofReal (δ ^ 2) * μ K + (2 * (ENNReal.ofReal c * μ K + ∫⁻ g in Kᶜ, ‖w g‖ₑ ^ 2 ∂ν) +
        2 * ∫⁻ g in Kᶜ, ‖w g‖ₑ ^ 2 ∂ν) := by
        gcongr
        exact off1.trans (by gcongr)
    _ = ENNReal.ofReal (δ ^ 2 * m + 2 * (c * m)) + 4 * ∫⁻ g in Kᶜ, ‖w g‖ₑ ^ 2 ∂ν := by
        rw [hmK, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (sq_nonneg δ),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul hc0, ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal (ε / 2) + 4 * ENNReal.ofReal (ε / 8) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; ring

theorem approximateIdentity_lintegral_sub_le (hD : IsFundamentalDomain Γ D μ) {w : G → ℂ} (hw : Continuous w) {α : G → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hα1 : ∫ h, α h ∂μ = 1) (hα2 : ∫⁻ h, ‖α h‖ₑ ∂μ ≤ 1) {ε : ℝ}
    (hsupp : ∀ h, α h ≠ 0 → ∫⁻ g in D, ‖w (g * h) - w g‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ε) :
    ∫⁻ g in D, ‖(∫ h, α h * w (g * h) ∂μ) - w g‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ε := by
  have e : ∀ g, (∫ h, α h * w (g * h) ∂μ) - w g = ∫ h, α h * (w (g * h) - w g) ∂μ := by
    intro g
    have i1 : Integrable (fun h => α h * w (g * h)) μ :=
      (hα.mul (hw.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hαc.mul_right
    have i2 : Integrable (fun h => α h * w g) μ :=
      (hα.mul continuous_const).integrable_of_hasCompactSupport hαc.mul_right
    simp_rw [mul_sub]
    rw [integral_sub i1 i2, integral_mul_const, hα1, one_mul]
  simp_rw [e]
  refine (kin μ D (F := fun g h => w (g * h) - w g) hα
    ((hw.comp (continuous_fst.mul continuous_snd)).sub (hw.comp continuous_fst))).trans ?_
  calc (∫⁻ h, ‖α h‖ₑ ∂μ) * ∫⁻ h, ‖α h‖ₑ * ∫⁻ g in D, ‖w (g * h) - w g‖ₑ ^ 2 ∂μ ∂μ ≤
      1 * ∫⁻ h, ‖α h‖ₑ * ENNReal.ofReal ε ∂μ := by
        refine mul_le_mul' hα2 (lintegral_mono fun h => ?_)
        by_cases h0 : α h = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hsupp h h0) bot_le
    _ = (∫⁻ h, ‖α h‖ₑ ∂μ) * ENNReal.ofReal ε := by
        rw [one_mul, lintegral_mul_const _ hα.enorm.measurable]
    _ ≤ 1 * ENNReal.ofReal ε := by gcongr
    _ = _ := one_mul _

theorem smoothing_lintegral_sq_ne_top (hD : IsFundamentalDomain Γ D μ) {w : G → ℂ} (hw : Continuous w) (hinv : ∀ (a : Γ) g, w (a * g) = w g)
    (hL : ∫⁻ g in D, ‖w g‖ₑ ^ 2 ∂μ ≠ ∞) {β : G → ℂ} (hβ : Continuous β) (hβc : HasCompactSupport β) :
    ∫⁻ g in D, ‖∫ h, β h * w (g * h) ∂μ‖ₑ ^ 2 ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (kin μ D (F := fun g h => w (g * h)) hβ (hw.comp (continuous_fst.mul continuous_snd)))
  have hf : ∫⁻ h, ‖β h‖ₑ ∂μ ≠ ∞ := ((hβ.integrable_of_hasCompactSupport hβc).2).ne
  simp_rw [iso μ hD hinv]
  rw [lintegral_mul_const _ hβ.enorm.measurable]
  exact ENNReal.mul_ne_top hf (ENNReal.mul_ne_top hf hL)

end ArtinGaloisProofs.SmoothL2Approximation
