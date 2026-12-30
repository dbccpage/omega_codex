import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.Deficiency
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights

noncomputable section
namespace FiniteCoverTheory.Converse.Thick
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {Z : Flow} {ξ h a c c' : ℝ} {U : Set Z} {f g : Set Z → ℝ} {G : Z → ℝ}

structure Part (ξ : ℝ) (U : Set Z) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ Z.pos ⁻¹' Ioo ξ (ξ + 1)
  nonempty : U.Nonempty

namespace Part
variable (u : Part ξ U)
include u

theorem part_subset_band : U ⊆ unitBand Z ξ := u.subset.trans (preimage_mono Ioo_subset_Ico_self)

theorem volume_le : volume U ≤ 1 := (measure_mono u.part_subset_band).trans (volume_band_eq_one Z ξ).le

theorem le_one : volume.real U ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top u.volume_le

theorem pos : 0 < volume.real U := ENNReal.toReal_pos (u.isOpen.measure_ne_zero _ u.nonempty) (ne_top_of_le_ne_top ENNReal.one_ne_top u.volume_le)

theorem mass_eq (h) : mass (constIndicatorProfile h U) = h * volume.real U := mass_slab_eq_mul_volume u.isOpen.measurableSet

theorem profile (p : 0 ≤ h) : IsOpenProfile (constIndicatorProfile h U) := isOpenProfile_slab₂ p u.isOpen u.subset

theorem mul_meanOver (p : 0 < h) (G) : volume.real U * meanOver (constIndicatorProfile h U) G = ∫ z in U, G z := by
  have := u.pos
  rw [meanOver, u.mass_eq]
  simp only [constIndicatorProfile, ← indicator_mul_left, integral_indicator u.isOpen.measurableSet, integral_const_mul]; field_simp

end Part

def OnParts (ξ : ℝ) (f : Set Z → ℝ) (c : ℝ) : Prop := ∀ (I : Type) (s : Finset I) (U : I → Set Z), (s : Set I).PairwiseDisjoint U →
  (∀ i ∈ s, Part ξ (U i)) → ∑ i ∈ s, volume.real (U i) * f (U i) ≤ c

theorem onParts_mean (i : IntegrableOn G (unitBand Z ξ)) (n : 0 ≤ G) (l : ∀ U, Part ξ U → volume.real U * f U ≤ ∫ z in U, G z) :
    OnParts ξ f (∫ z in unitBand Z ξ, G z) := fun I s U d u => by
  grw [Finset.sum_le_sum fun k m => l _ (u k m), ← integral_biUnion_finset s (fun k m => (u k m).isOpen.measurableSet) d fun k m => i.mono_set (u k m).part_subset_band]
  exact setIntegral_mono_set i (.of_forall n) (.of_forall (iUnion₂_subset fun k m => (u k m).part_subset_band))

namespace OnParts

theorem const (Z : Flow) (ξ) (p : 0 ≤ c) : OnParts ξ (fun _ : Set Z => c) c := by
  simpa [Measure.real] using onParts_mean (Z := Z) (ξ := ξ) (f := fun _ => c) (integrable_const c) (fun _ => p) fun U _ => by simp

theorem mono (k : OnParts ξ g c) (l : c ≤ c') (m : ∀ U, Part ξ U → f U ≤ g U) : OnParts ξ f c' := fun I s U d u => by
  grw [← l, ← k I s U d u]; gcongr with i x; exact m _ (u i x)

theorem add (k : OnParts ξ f c) (l : OnParts ξ g c') : OnParts ξ (fun U => f U + g U) (c + c') := fun I s U d u => by
  simpa only [mul_add, Finset.sum_add_distrib] using add_le_add (k I s U d u) (l I s U d u)

theorem mul (k : OnParts ξ f c) (a : ℝ) (p : 0 ≤ a := by positivity) : OnParts ξ (fun U => a * f U) (a * c) := fun I s U d u => by
  simpa only [Finset.mul_sum, mul_left_comm] using mul_le_mul_of_nonneg_left (k I s U d u) p

theorem integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → Set Z → ℝ} (k : ∀ t, OnParts ξ (f t) c) :
    OnParts ξ (fun U => ∫ t, f t U ∂μ) (μ.real univ * c) := fun I s U d u => by
  classical
  let r := s.filter fun i => Integrable (f · (U i)) μ
  have e i (m : i ∈ r) := (Finset.mem_filter.1 m).2.const_mul (volume.real (U i))
  rw [← Finset.sum_filter_of_ne (p := fun i => Integrable (f · (U i)) μ) fun i _ n => .of_integral_ne_zero (right_ne_zero_of_mul n)]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum r e, ← smul_eq_mul, ← integral_const]
  exact integral_mono (integrable_finsetSum r e) (integrable_const c) fun t =>
    k t I r U (d.subset (Finset.filter_subset ..)) fun i m => u i (Finset.mem_of_mem_filter i m)

theorem abs_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → Set Z → ℝ} (k : ∀ t, OnParts ξ (|f t ·|) c) :
    OnParts ξ (fun U => |∫ t, f t U ∂μ|) (μ.real univ * c) := (integral μ k).mono le_rfl fun _ _ => abs_integral_le_integral_abs

theorem integral_le (p : 0 < h) (s : Stepwise G) (k : OnParts ξ (fun U => |meanOver (constIndicatorProfile h U) G - a|) c) : ∫ z in unitBand Z ξ, |G z - a| ≤ c := by
  classical
  let U x := cellOf G x ∩ Z.pos ⁻¹' Ioo ξ (ξ + 1)
  have o x : IsOpen (U x) := (isOpen_cellOf G x).inter (isOpen_Ioo.preimage Z.continuous_pos)
  have u x (m : x ∈ s.finite.toFinset.filter fun x => (U x).Nonempty) : Part ξ (U x) := ⟨o x, inter_subset_right, (Finset.mem_filter.1 m).2⟩
  have P := s.isPartition (bar Z 1 ξ (ξ + 1))
  refine le_trans (le_of_eq ?_) (k ℝ _ U ((P.disjoint.subset (Finset.filter_subset ..)).mono fun _ => inter_subset_left) u)
  rw [← integral_indicator (band_measurableSet Z ξ), integral_congr_ae (g := fun z => bar Z 1 ξ (ξ + 1) z * |G z - a|)
    ((ae_pos_ne Z ξ).mono fun z n => by simp [constIndicatorProfile, unitBand, indicator, n.symm.le_iff_lt]),
    P.integral_eq (c := (|· - a|)) (isOpen_bar zero_le_one ..).profile.integrable fun x _ z m _ => by rw [eq_of_mem_cellOf m], Finset.sum_filter]
  refine Finset.sum_congr rfl fun x m => ?_
  rw [bar, constIndicatorProfile, indicator_indicator, ← constIndicatorProfile, mass_slab_eq_mul_volume (o x).measurableSet, one_mul]
  split_ifs with n
  · have v := u x (Finset.mem_filter.2 ⟨m, n⟩)
    dsimp only
    rw [meanOver_congr (ψ := constIndicatorProfile h (U x)) (F := G) (G := fun _ => x) fun z e => eq_of_mem_cellOf (mem_of_indicator_ne_zero e).1,
      meanOver_const (v.mass_eq h ▸ mul_pos p v.pos)]
  · simp [not_nonempty_iff_eq_empty.1 n]

end OnParts

theorem integrableOn_stepwise (s : Stepwise G) (ξ) : IntegrableOn G (unitBand Z ξ) :=
  let ⟨b, l⟩ := s.finite.isBounded.exists_norm_le
  Integrable.of_bound s.aestronglyMeasurable.restrict b (.of_forall fun z => l _ ⟨z, rfl⟩)

def InMean (ξ : ℝ) (G : Z → ℝ) (c : ℝ) : Prop := ∃ F, IntegrableOn F (unitBand Z ξ) ∧ G ≤ F ∧ ∫ z in unitBand Z ξ, F z ≤ c

namespace InMean
variable {F : Z → ℝ}

theorem of_le (l : ∫ z in unitBand Z ξ, G z ≤ c) (b : BddReal G := by fun_prop) : InMean ξ G c := ⟨G, b.integrable, le_rfl, l⟩

theorem mono (k : InMean ξ F c) (l : c ≤ c') (m : ∀ z, G z ≤ F z) : InMean ξ G c' := k.imp fun _ ⟨a, b, d⟩ => ⟨a, le_trans m b, d.trans l⟩

theorem add (k : InMean ξ F c) (l : InMean ξ G c') : InMean ξ (fun z => F z + G z) (c + c') :=
  let ⟨_, a, b, d⟩ := k; let ⟨_, a', b', d'⟩ := l
  ⟨_, a.add a', add_le_add b b', (integral_add' a a').trans_le (add_le_add d d')⟩

theorem mul (k : InMean ξ F c) (a : ℝ) (p : 0 ≤ a := by positivity) : InMean ξ (fun z => a * F z) (a * c) :=
  let ⟨_, i, b, d⟩ := k
  ⟨_, i.const_mul a, fun z => mul_le_mul_of_nonneg_left (b z) p, by grw [integral_const_mul, d]⟩

theorem integral_le (k : InMean ξ G c) (n : ∀ z, 0 ≤ G z) : ∫ z in unitBand Z ξ, G z ≤ c :=
  let ⟨_, i, b, d⟩ := k
  (integral_mono_of_nonneg (.of_forall n) i (.of_forall b)).trans d

theorem exists_le (k : InMean ξ G c) : ∃ z, G z ≤ c :=
  let ⟨_, i, b, d⟩ := k
  (exists_le_integral i).imp fun z l => (b z).trans (l.trans d)

theorem onParts (k : InMean ξ F c) (n : ∀ z, 0 ≤ F z) (p : 0 < h) (s : Stepwise G) (l : ∀ z, G z ≤ F z) : OnParts ξ (fun U => meanOver (constIndicatorProfile h U) G) c := by
  obtain ⟨E, i, b, d⟩ := k
  refine (onParts_mean i (le_trans n b) fun U u => ?_).mono d fun _ _ => le_rfl
  rw [u.mul_meanOver p]
  exact integral_mono ((integrableOn_stepwise s ξ).mono_set u.part_subset_band) (i.mono_set u.part_subset_band) (le_trans l b)

end InMean
end FiniteCoverTheory.Converse.Thick
