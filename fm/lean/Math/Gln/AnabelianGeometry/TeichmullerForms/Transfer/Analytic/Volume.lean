import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Domain

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory
open scoped ENNReal

variable {d : ℕ} {M : RiemannDomain d} {s : (Fin d → ℂ) → M} {U : Set (Fin d → ℂ)}

instance instMeasureSpaceCarrier : MeasureSpace M :=
  letI := borel M
  ⟨volume.bind fun x => Measure.count.restrict (M.proj ⁻¹' {x})⟩

instance instBorelSpaceCarrier : BorelSpace M := ⟨rfl⟩

theorem IsSection.measurableSet_preimage (h : IsSection s U) {A : Set M} (hA : MeasurableSet A) :
    MeasurableSet (s ⁻¹' A ∩ U) := by
  convert h.isOpen.measurableSet.subtype_image
    ((h.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).measurable hA) using 1
  ext; simp

theorem IsSection.count_fibre (h : IsSection s U) (A : Set M) (x : Fin d → ℂ) :
    Measure.count (A ∩ s '' U ∩ M.proj ⁻¹' {x}) = (s ⁻¹' A ∩ U).indicator 1 x := by
  have := h.proj_eq
  by_cases hx : x ∈ s ⁻¹' A ∩ U
  · rw [indicator_of_mem hx, show A ∩ s '' U ∩ M.proj ⁻¹' {x} = {s x} by ext; grind]
    simp
  · rw [indicator_of_notMem hx, show A ∩ s '' U ∩ M.proj ⁻¹' {x} = ∅ by ext; grind]
    simp

theorem measurable_count_fibre : Measurable fun x => Measure.count.restrict (M.proj ⁻¹' {x}) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  rcases isEmpty_or_nonempty M with _ | _
  · simp [eq_empty_of_isEmpty A]
  choose r hr h using exists_isSection_sheet (M := M)
  obtain ⟨p, hp⟩ := isLindelof_univ.indexed_countable_subcover _ (fun p => (h p).isOpen_image)
    fun p _ => mem_iUnion.2 ⟨p, _, mem_ball_self (hr p), sheet_proj p⟩
  let V n := sheet (p n) '' ball (M.proj (p n)) (r (p n))
  have hV n : MeasurableSet (A ∩ disjointed V n) :=
    hA.inter (.disjointed (fun n => (h (p n)).isOpen_image.measurableSet) n)
  rw [show A = ⋃ n, A ∩ disjointed V n by
    rw [← inter_iUnion, iUnion_disjointed, univ_subset_iff.1 hp, inter_univ]]
  simp_rw [measure_iUnion (f := fun n => A ∩ disjointed V n)
    (fun i j hij => (disjoint_disjointed V hij).mono inter_subset_right inter_subset_right) hV]
  refine Measurable.tsum fun n => ?_
  convert (measurable_one (α := ℝ≥0∞)).indicator ((h (p n)).measurableSet_preimage (hV n)) with x
  rw [← (h (p n)).count_fibre, Measure.restrict_apply (hV n),
    inter_eq_left.2 (inter_subset_right.trans (disjointed_subset V n))]

theorem volume_apply {A : Set M} (hA : MeasurableSet A) :
    volume A = ∫⁻ x, Measure.count (A ∩ M.proj ⁻¹' {x}) :=
  (Measure.bind_apply hA measurable_count_fibre.aemeasurable).trans (by simp [hA])

theorem lintegral_eq_lintegral_tsum {G : M → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p = ∫⁻ x, ∑' p : M.proj ⁻¹' {x}, G p := by
  refine (Measure.lintegral_bind measurable_count_fibre.aemeasurable hG.aemeasurable).trans
    (lintegral_congr fun x => ?_)
  rw [← lintegral_indicator (continuous_proj.measurable (.singleton x)), lintegral_count, tsum_subtype]

theorem quasiMeasurePreserving_proj : Measure.QuasiMeasurePreserving M.proj := by
  refine ⟨continuous_proj.measurable, .mk fun A hA h0 => ?_⟩
  rw [Measure.map_apply continuous_proj.measurable hA, volume_apply (continuous_proj.measurable hA)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  simp [← preimage_inter, inter_singleton_eq_empty.2 hx]

theorem IsSection.aemeasurable (h : IsSection s U) : AEMeasurable s (volume.restrict U) :=
  h.continuousOn.aemeasurable h.isOpen.measurableSet

theorem IsSection.map_volume (h : IsSection s U) : (volume.restrict U).map s = volume.restrict (s '' U) := by
  ext A hA
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable hA, Measure.restrict_apply' h.isOpen.measurableSet,
    Measure.restrict_apply hA, volume_apply (hA.inter h.isOpen_image.measurableSet)]
  simp only [h.count_fibre, lintegral_indicator_one (h.measurableSet_preimage hA)]

theorem IsSection.measurableEmbedding (h : IsSection s U) : MeasurableEmbedding fun x : U => s x :=
  ContinuousOn.measurableEmbedding h.isOpen.measurableSet h.continuousOn h.injOn

theorem IsSection.measurePreserving (h : IsSection s U) :
    MeasurePreserving (fun x : U => s x) (volume.comap Subtype.val) (volume.restrict (s '' U)) := by
  refine ⟨h.measurableEmbedding.measurable, ?_⟩
  have := h.aemeasurable
  rw [← h.map_volume]
  rw [← map_comap_subtype_coe h.isOpen.measurableSet] at this ⊢
  exact (this.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable).symm

theorem IsSection.lintegral_image (h : IsSection s U) (G : M → ℝ≥0∞) :
    ∫⁻ p in s '' U, G p = ∫⁻ x in U, G (s x) := by
  rw [← h.measurePreserving.lintegral_comp_emb h.measurableEmbedding,
    ← lintegral_subtype_comap h.isOpen.measurableSet]

theorem IsSection.integral_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : IsSection s U)
    (G : M → V) : ∫ p in s '' U, G p = ∫ x in U, G (s x) := by
  rw [← h.measurePreserving.integral_comp h.measurableEmbedding,
    ← integral_subtype_comap h.isOpen.measurableSet]

theorem IsSection.ae_image (h : IsSection s U) {P : M → Prop} :
    (∀ᵐ p ∂volume.restrict (s '' U), P p) ↔ ∀ᵐ x ∂volume.restrict U, P (s x) := by
  rw [← h.measurePreserving.map_eq, h.measurableEmbedding.ae_map_iff,
    ae_restrict_iff_subtype h.isOpen.measurableSet]

theorem IsSection.volume_image (h : IsSection s U) : volume (s '' U) = volume U := by
  simpa using h.lintegral_image 1

instance instIsLocallyFiniteMeasureCarrierVolume : IsLocallyFiniteMeasure (volume : Measure M) where
  finiteAtNhds p := by
    obtain ⟨r, hr, h⟩ := exists_isSection_sheet p
    exact ⟨_, h.isOpen_image.mem_nhds ⟨_, mem_ball_self hr, sheet_proj p⟩,
      h.volume_image ▸ measure_ball_lt_top⟩

theorem exists_isSection_subset {p : M} {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ r > 0, IsSection (sheet p) (ball (M.proj p) r) ∧ sheet p '' ball (M.proj p) r ⊆ V := by
  obtain ⟨r, hr, h⟩ := exists_isSection_sheet p
  obtain ⟨r', hr', h'⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds _ hr) (tendsto_sheet p hV))
  exact ⟨r', hr', h.mono isOpen_ball fun x hx => (h' hx).1, image_subset_iff.2 fun x hx => (h' hx).2⟩

instance instIsOpenPosMeasureCarrierVolume : (volume : Measure M).IsOpenPosMeasure where
  open_pos V hV := fun ⟨p, hp⟩ => by
    obtain ⟨r, hr, h, h'⟩ := exists_isSection_subset (hV.mem_nhds hp)
    exact ((h.volume_image ▸ measure_ball_pos _ _ hr).trans_le (measure_mono h')).ne'

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
