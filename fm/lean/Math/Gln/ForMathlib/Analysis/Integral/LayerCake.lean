import Gln.ForMathlib.Compatibility02.Zeta
later_mathlib

open MeasureTheory Set NNReal Filter Topology

namespace Real

variable {a b : ℝ}

theorem measurableEmbedding_exp : MeasurableEmbedding exp :=
  continuous_exp.measurableEmbedding exp_injective

noncomputable def mulHaar : Measure ℝ := volume.map exp
deriving SFinite

theorem mulHaar_apply (U : Set ℝ) : mulHaar U = volume (exp ⁻¹' U) :=
  measurableEmbedding_exp.map_apply ..

theorem mulHaar_absolutelyContinuous : mulHaar ≪ volume := by
  have change := map_withDensity_abs_det_fderiv_eq_addHaar volume (s := univ) .univ
    (fun x _ => (hasDerivAt_exp x).hasFDerivAt.hasFDerivWithinAt) exp_injective.injOn
  refine .trans ?_ (change.absolutelyContinuous.trans Measure.absolutelyContinuous_restrict)
  simpa using!
    (withDensity_absolutelyContinuous' (by fun_prop) (by simp [exp_pos])).map measurable_exp

theorem integral_mulHaar (f : ℝ → ℝ) : ∫ μ, f μ ∂mulHaar = ∫ μ in Ioi 0, f μ / μ := by
  rw [mulHaar, measurableEmbedding_exp.integral_map, ← GeneralLemmas.integral_comp_exp]
  simp [mul_div_cancel₀]

theorem preimage_exp_Ioc (pos : 0 < a) (le : a ≤ b) : exp ⁻¹' Ioc a b = Ioc (log a) (log b) := by
  ext
  simp [log_lt_iff_lt_exp pos, le_log_iff_exp_le (pos.trans_le le)]

theorem mulHaar_Ioc_lt_top (pos : 0 < a) (b : ℝ) : mulHaar (Ioc a b) < ⊤ := by
  obtain le | le := le_total a b
  · simp [mulHaar_apply, preimage_exp_Ioc pos le]
  · simp [le]

instance {h : ℝ≥0} [NeZero h] : IsFiniteMeasure (mulHaar.restrict (Ioc (1 / h) b)) :=
  ⟨by simpa using mulHaar_Ioc_lt_top (by simpa using NeZero.pos h) b⟩

theorem mulHaar_real_Ioc (pos : 0 < a) (le : a ≤ b) : mulHaar.real (Ioc a b) = log (b / a) := by
  rw [Measure.real, mulHaar_apply, preimage_exp_Ioc pos le, log_div (pos.trans_le le).ne' pos.ne']
  exact volume_real_Ioc_of_le (log_le_log pos le)

theorem mulHaar_restrict_real (one_lt : 1 < a) (pos : 0 < b) (U : Set ℝ) :
    (mulHaar.restrict (Ioc (1 / b) (a / b))).real U =
      log a * (volume.restrict (Icc (0 : ℝ) 1)).real ((a ^ · / b) ⁻¹' U) := by
  have slope := log_pos one_lt
  have affine : (a ^ · / b) = exp ∘ (· + -log b) ∘ (log a * ·) := funext fun u => by
    simp [← sub_eq_add_neg, exp_sub, exp_log pos, rpow_def_of_pos (one_pos.trans one_lt)]
  have scale (V) : volume ((a ^ · / b) ⁻¹' V : Set ℝ) = .ofReal |(log a)⁻¹| * mulHaar V := by
    rw [affine, preimage_comp, preimage_comp, volume_preimage_mul_left slope.ne',
      measure_preimage_add_right, mulHaar_apply]
  have interval : Ioc (0 : ℝ) 1 = (a ^ · / b) ⁻¹' Ioc (a ^ (0 : ℝ) / b) (a ^ (1 : ℝ) / b) := by
    simp [Set.ext_iff, div_lt_div_iff_of_pos_right pos, div_le_div_iff_of_pos_right pos,
      rpow_lt_rpow_left_iff one_lt, rpow_le_rpow_left_iff one_lt, -rpow_zero, -rpow_one]
  rw [← restrict_Ioc_eq_restrict_Icc, measureReal_restrict_apply' measurableSet_Ioc,
    measureReal_restrict_apply' measurableSet_Ioc, interval, ← preimage_inter]
  simp [Measure.real, scale, abs_of_pos slope, slope.le, slope.ne', -preimage_inter]

end Real

namespace ModP

def profiles : Subalgebra ℝ≥0 (ℝ → ℝ≥0) where
  carrier := {f | Measurable f ∧ BddAbove (range f)}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.range_add hg.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.range_mul hg.2⟩
  algebraMap_mem' c := ⟨measurable_const, c, forall_mem_range.2 fun _ => le_rfl⟩

def Profile : Type := profiles
deriving CommSemiring, Module ℝ≥0

namespace Profile

instance : FunLike Profile ℝ ℝ≥0 := ⟨Subtype.val, Subtype.val_injective⟩

@[ext] theorem ext {γ δ : Profile} (h : ∀ μ, γ μ = δ μ) : γ = δ := DFunLike.ext _ _ h

@[simp] theorem coe_mk (f : ℝ → ℝ≥0) (hf) : DFunLike.coe (F := Profile) ⟨f, hf⟩ = f := rfl

@[fun_prop] theorem measurable (γ : Profile) : Measurable γ := γ.2.1

theorem exists_upper_bound (γ : Profile) : ∃ C : ℝ≥0, ∀ μ, γ μ ≤ C :=
  γ.2.2.imp fun _ hC μ => hC (mem_range_self μ)

theorem exists_uniform_bound_of_finite {σ : Type*} [Finite σ] (γ : σ → Profile) :
    ∃ C : ℝ≥0, ∀ s μ, γ s μ ≤ C := by
  choose C le using fun s => (γ s).exists_upper_bound
  exact (Finite.exists_le C).imp fun _ bound s μ => (le s μ).trans (bound s)

def ofLE (f : ℝ → ℝ≥0) (hf : Measurable f) (γ : Profile) (c : ℝ≥0) (h : ∀ μ, f μ ≤ c * γ μ) :
    Profile :=
  ⟨f, hf, γ.exists_upper_bound.elim fun C hC =>
    ⟨c * C, forall_mem_range.2 fun μ => by grw [h μ, hC μ]⟩⟩

@[simp] theorem coe_ofLE (f : ℝ → ℝ≥0) (hf : Measurable f) (γ : Profile) (c : ℝ≥0)
    (h : ∀ μ, f μ ≤ c * γ μ) : ⇑(ofLE f hf γ c h) = f := rfl

def const (c : ℝ≥0) : Profile := ⟨_, profiles.algebraMap_mem c⟩

@[simp] theorem const_apply (c : ℝ≥0) (μ : ℝ) : const c μ = c := rfl

noncomputable instance instSub : Sub Profile :=
  ⟨fun γ δ => ofLE (fun μ => γ μ - δ μ) (γ.measurable.sub δ.measurable) γ 1 fun _ => by simp⟩

noncomputable instance : Min Profile :=
  ⟨fun γ δ => ofLE (fun μ => min (γ μ) (δ μ)) (γ.measurable.min δ.measurable) γ 1
    fun _ => by simp⟩

instance : PartialOrder Profile := .lift (fun γ => (γ : ℝ → ℝ≥0)) DFunLike.coe_injective

@[simp] theorem zero_apply (μ : ℝ) : (0 : Profile) μ = 0 := rfl

@[simp] theorem one_apply (μ : ℝ) : (1 : Profile) μ = 1 := rfl

@[simp] theorem add_apply (γ δ : Profile) (μ : ℝ) : (γ + δ) μ = γ μ + δ μ := rfl

@[simp] theorem smul_apply (c : ℝ≥0) (γ : Profile) (μ : ℝ) : (c • γ) μ = c * γ μ := rfl

@[simp] theorem sub_apply (γ δ : Profile) (μ : ℝ) : (γ - δ) μ = γ μ - δ μ := rfl

@[simp] theorem mul_apply (γ δ : Profile) (μ : ℝ) : (γ * δ) μ = γ μ * δ μ := rfl

@[simp] theorem inf_apply (γ δ : Profile) (μ : ℝ) : (γ ⊓ δ) μ = min (γ μ) (δ μ) := rfl

@[simp] theorem sum_apply {ι : Type} (T : Finset ι) (γ : ι → Profile) (μ : ℝ) :
    (∑ i ∈ T, γ i) μ = ∑ i ∈ T, γ i μ := by
  induction T using Finset.cons_induction <;> simp_all

theorem le_def {γ δ : Profile} : γ ≤ δ ↔ ∀ μ, γ μ ≤ δ μ := Iff.rfl

noncomputable def indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S) : Profile :=
  ofLE (S.indicator γ) (γ.measurable.indicator hS) γ 1 fun μ => by
    simpa using indicator_le_self S γ μ

@[simp] theorem coe_indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S) :
    ⇑(γ.indicator S hS) = S.indicator γ := rfl

noncomputable def ramp (t : ℝ≥0) : Profile :=
  ofLE (fun μ => min μ.toNNReal t) (by fun_prop) 1 t (by simp)

variable (m : Measure ℝ) [IsFiniteMeasure m]

theorem integrable_mul (γ δ : Profile) : Integrable (fun μ => (γ μ * δ μ : ℝ)) m :=
  have ⟨C, le⟩ := (γ * δ).exists_upper_bound
  .of_bound (by fun_prop) C (.of_forall (by simpa using mod_cast le))

def superlevelSet (γ : Profile) (θ : ℝ≥0) : {U : Set ℝ // MeasurableSet U} :=
  ⟨{μ | θ ≤ γ μ}, measurableSet_le measurable_const γ.measurable⟩

@[gcongr] theorem superlevelSet_mono {γ δ : Profile} {θ θ' : ℝ≥0} (le : γ ≤ δ) (ge : θ' ≤ θ) :
    γ.superlevelSet θ ≤ δ.superlevelSet θ' :=
  fun μ mem => ge.trans (le_trans mem (le μ))

theorem tendsto_measureReal_superlevelSet (γ : Profile) (θ : ℝ≥0) :
    Tendsto (fun s => m.real (γ.superlevelSet s)) (𝓝[<] θ) (𝓝 (m.real (γ.superlevelSet θ))) := by
  refine (ENNReal.tendsto_toReal (by finiteness)).comp <|
    tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ m
      (fun s => (γ.superlevelSet s).2) fun μ => ?_
  obtain le | lt := le_or_gt θ (γ μ)
  · exact eventually_nhdsWithin_of_forall fun s below => iff_of_true (le_trans below.le le) le
  · filter_upwards [Ioo_mem_nhdsLT lt] with s mem using iff_of_false mem.1.not_ge lt.not_ge

theorem integral_sum_setIntegral_superlevelSet {ι : Type} (s : Finset ι) (γ δ : ι → Profile)
    (m : ι → Measure ℝ) [∀ i, IsFiniteMeasure (m i)] :
    ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, ∫ μ in (γ i).superlevelSet t.toNNReal, (δ i μ : ℝ) ∂m i =
      ∑ i ∈ s, ∫ μ, (γ i μ * δ i μ : ℝ) ∂m i := by
  let F (i) (t μ : ℝ) : ℝ := (Iic (γ i μ : ℝ)).indicator (fun _ => δ i μ) t
  have vertical (i μ) : ∫ t in Ioi 0, F i t μ = γ i μ * δ i μ := by
    simp [F, integral_indicator, Iic_inter_Ioi]
  have horizontal (i t) :
      ∫ μ, F i t μ ∂m i = ∫ μ in (γ i).superlevelSet t.toNNReal, (δ i μ : ℝ) ∂m i := by
    rw [← integral_indicator (superlevelSet _ _).2]
    simp [F, superlevelSet, indicator_apply, Real.toNNReal_le_iff_le_coe]
  have integrable (i) : Integrable (F i).uncurry ((volume.restrict (Ioi 0)).prod (m i)) := by
    have measurable : Measurable (F i).uncurry :=
      .ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
    refine (integrable_prod_iff' measurable.aestronglyMeasurable).2 ⟨.of_forall fun μ => ?_, ?_⟩
    · simp [F, integrable_indicator_iff, IntegrableOn, Iic_inter_Ioi]
    · simpa [F, norm_indicator_eq_indicator_norm, ← vertical] using (γ i).integrable_mul _ (δ i)
  simp only [← vertical, ← horizontal, ← integral_integral_swap (integrable _)]
  exact integral_finsetSum _ fun i _ => (integrable i).integral_prod_left

theorem integral_integral_sum_superlevelSet {ι : Type} (s : Finset ι) (γ δ : ι → Profile) :
    ∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ),
      ∑ i ∈ s, m.real ((γ i).superlevelSet t.toNNReal ∩ (δ i).superlevelSet t'.toNNReal) =
      ∑ i ∈ s, ∫ μ, (γ i μ * δ i μ : ℝ) ∂m := by
  rw [← integral_sum_setIntegral_superlevelSet]
  congr! 2 with t
  simpa [measureReal_restrict_apply (superlevelSet _ _).2, inter_comm] using
    integral_sum_setIntegral_superlevelSet s δ 1 fun i => m.restrict ((γ i).superlevelSet t.toNNReal)

end Profile

end ModP
