import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open BoxIntegral MeasureTheory Complex Set
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι]

def intPoint (n : ι → ℤ) : ι → ℝ := fun i => (n i : ℝ)

omit [Fintype ι] in
lemma coe_unitPartition_box_one (n : ι → ℤ) :
    (unitPartition.box 1 n : Set (ι → ℝ)) = Set.univ.pi fun i => Set.Ioc (n i : ℝ) (n i + 1) := by
  ext t; simp [unitPartition.mem_box_iff]

lemma hasSum_setIntegral_unitPartition_box_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (ι → ℝ) → E}
    (hg : Integrable g) : HasSum (fun n : ι → ℤ => ∫ t in unitPartition.box 1 n, g t) (∫ t, g t) := by
  have h := hasSum_integral_iUnion (μ := volume) (f := g) (fun n : ι → ℤ => (unitPartition.box 1 n).measurableSet_coe)
    (fun _ _ => unitPartition.disjoint.1) hg.integrableOn
  rwa [Set.iUnion_eq_univ_iff.2 fun t => ⟨_, unitPartition.mem_box_iff_index.2 rfl⟩, setIntegral_univ] at h

lemma setIntegral_unitPartition_box_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (ι → ℝ) → E)
    (n : ι → ℤ) : ∫ t in unitPartition.box 1 n, g t = ∫ t in unitPartition.box 1 (0 : ι → ℤ), g (t + intPoint n) := by
  rw [← (measurePreserving_add_right volume (intPoint n)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) g]
  congr 1
  apply congrArg (Measure.restrict volume)
  ext t
  simp [coe_unitPartition_box_one, intPoint, add_comm (n _ : ℝ)]

theorem setIntegral_cube_comp_sub_left {ι : Type} [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℂ}
    (hF : ∀ i v, F (v + Pi.single i 1) = F v) (v0 : ι → ℝ) :
    ∫ v in Set.Icc (0 : ι → ℝ) 1, F (v0 - v) = ∫ v in Set.Icc (0 : ι → ℝ) 1, F v := by
  set b := Pi.basisFun ℝ ι
  let P : AddSubgroup (ι → ℝ) :=
    { carrier := {g | ∀ x, F (g + x) = F x}
      zero_mem' := by simp
      add_mem' := fun {g g'} hg hg' x => by rw [add_assoc, hg, hg']
      neg_mem' := fun {g} hg x => by
        show F (-g + x) = F x
        rw [← hg (-g + x), add_neg_cancel_left] }
  have hP : Submodule.span ℤ (Set.range b) ≤ P.toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    intro x
    rw [add_comm, show b i = Pi.single i (1 : ℝ) by simp [b]]
    exact hF i x
  let G := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : Countable G := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hinv : ∀ (g : G) (x : ι → ℝ), F (g +ᵥ x) = F x := fun g x => hP g.2 x
  set a : ι → ℝ := v0 - 1 with hadef
  have hfd := ZSpan.isAddFundamentalDomain' b volume
  have hfd' : IsAddFundamentalDomain G ((fun x => x - a) ⁻¹' ZSpan.fundamentalDomain b) volume := by
    refine IsAddFundamentalDomain.mk'
      (((measurable_id.sub_const a) (ZSpan.fundamentalDomain_measurableSet b)).nullMeasurableSet) fun x => ?_
    have h := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (x - a)
    refine (existsUnique_congr fun g => ?_).mp h
    rw [Set.mem_preimage]
    show (g : ι → ℝ) + (x - a) ∈ _ ↔ (g : ι → ℝ) + x - a ∈ _
    rw [add_sub_assoc]
  have e1 : ZSpan.fundamentalDomain b =ᵐ[volume] Set.Icc (0 : ι → ℝ) 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun]
    exact Measure.univ_pi_Ico_ae_eq_Icc (f := fun _ : ι => (0 : ℝ)) (g := fun _ : ι => (1 : ℝ))
  have e2 : ((fun x => x - a) ⁻¹' ZSpan.fundamentalDomain b : Set (ι → ℝ)) =ᵐ[volume] Set.Icc a v0 := by
    have : ((fun x => x - a) ⁻¹' ZSpan.fundamentalDomain b : Set (ι → ℝ)) = Set.pi Set.univ fun i => Set.Ico (a i) (v0 i) := by
      ext x
      simp only [ZSpan.fundamentalDomain_pi_basisFun, b, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico,
        Pi.sub_apply, hadef, Pi.one_apply]
      constructor <;> intro h i <;> constructor <;> linarith [h i]
    rw [this]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  rw [← setIntegral_congr_set (f := F) e1, hfd.setIntegral_eq hfd' hinv, setIntegral_congr_set e2,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine Eq.trans (Eq.symm (integral_sub_left_eq_self _ volume v0)) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have : v0 - x ∈ Set.Icc (0 : ι → ℝ) 1 ↔ x ∈ Set.Icc a v0 := by
    simp only [Set.mem_Icc, Pi.le_def, Pi.sub_apply, hadef, Pi.zero_apply, Pi.one_apply]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> intro i <;> linarith [h1 i, h2 i]
  by_cases hx : x ∈ Set.Icc a v0
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (this.mpr hx)]
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt this.mp hx)]

scoped instance isAddHaarMeasure_volume_pi_prod : (volume : Measure ((ι → ℝ) × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

def cubeProdMeasure (ι : Type) [Fintype ι] : Measure ((ι → ℝ) × ℝ) :=
  (volume.restrict (Icc (0 : ι → ℝ) 1)).prod volume

def floorBox (n : ι → ℤ) : Set ((ι → ℝ) × ℝ) := {p | ∀ i, ⌊p.1 i⌋ = n i}

theorem measurableSet_floorBox (n : ι → ℤ) : MeasurableSet (floorBox n) := by
  have : floorBox n = ⋂ i, (fun p : (ι → ℝ) × ℝ => ⌊p.1 i⌋) ⁻¹' {n i} := by
    ext p; simp [floorBox]
  rw [this]
  exact MeasurableSet.iInter fun i => (Measurable.floor (by fun_prop)) (measurableSet_singleton _)

theorem cubeProdMeasure_eq_restrict : cubeProdMeasure ι = volume.restrict (floorBox (0 : ι → ℤ)) := by
  have h1 : floorBox (0 : ι → ℤ) = (univ.pi fun _ => Ico (0 : ℝ) 1) ×ˢ univ := by
    ext p; simp [floorBox, Int.floor_eq_zero_iff]
  have h2 : (volume : Measure (ι → ℝ)).restrict (Icc (0 : ι → ℝ) 1) =
      volume.restrict (univ.pi fun _ => Ico (0 : ℝ) 1) := by
    apply Measure.restrict_congr_set
    exact (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : ι => (volume : Measure ℝ)) (f := 0) (g := 1)).symm
  rw [cubeProdMeasure, h1, h2, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

def intShift (n : ι → ℤ) : (ι → ℝ) × ℝ := (intPoint n, 0)

theorem integrable_comp_add_intShift {E : Type} [NormedAddCommGroup E] (f : (ι → ℝ) × ℝ → E) (hf : Integrable f) (n : ι → ℤ) :
    Integrable (fun p => f (p + intShift n)) (cubeProdMeasure ι) := by
  rw [cubeProdMeasure_eq_restrict]; exact (hf.comp_add_right (intShift n)).integrableOn

theorem hasSum_integral_comp_add_intShift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → ℝ) × ℝ → E) (hf : Integrable f) :
    HasSum (fun n : ι → ℤ => ∫ p, f (p + intShift n) ∂(cubeProdMeasure ι)) (∫ p, f p) := by
  have hU : ⋃ n : ι → ℤ, floorBox n = univ := by
    ext p; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨fun i => ⌊p.1 i⌋, fun i => rfl⟩
  have h := hasSum_integral_iUnion (μ := volume) (f := f) (s := fun n : ι → ℤ => floorBox n) measurableSet_floorBox
    (by
      intro a b hab
      rw [Function.onFun, Set.disjoint_left]
      intro p h1 h2
      exact hab (funext fun i => (h1 i).symm.trans (h2 i))) hf.integrableOn
  rw [hU, Measure.restrict_univ] at h
  convert h using 2 with n
  rw [cubeProdMeasure_eq_restrict, ← integral_indicator (measurableSet_floorBox _), ← integral_indicator (measurableSet_floorBox _),
    ← integral_add_right_eq_self ((floorBox n).indicator f) (intShift n)]
  congr 1
  funext p
  have : p ∈ floorBox (0 : ι → ℤ) ↔ p + intShift n ∈ floorBox n := by simp [floorBox, intShift, intPoint]
  by_cases hp : p ∈ floorBox (0 : ι → ℤ)
  · rw [indicator_of_mem hp, indicator_of_mem (this.1 hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (this.2 h))]

theorem integrable_tsum_of_summable_integral_norm {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Countable ι] {F : ι → α → ℂ}
    (hF : ∀ i, Integrable (F i) μ) (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  refine ⟨AEStronglyMeasurable.tsum fun i => (hF i).1, ?_⟩
  have h1 : ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
    lintegral_mono fun a => enorm_tsum_le_tsum_enorm
  refine h1.trans_lt ?_
  rw [lintegral_tsum fun i => (hF i).1.enorm]
  have : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i =>
    (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

end AnalyticNumberTheory
