import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.CuspFormBound

namespace FormsAsCovers.Infinity.True.ResonantSeries

open MeasureTheory Filter Topology
open Newton (invertibles times wirtingerDeriv tw)
open Capelli (Mat Weights)
open scoped ContDiff

noncomputable section

variable {n : ℕ} {K : ℕ∞} {b c : Mat n → ℂ} {g h : Mat n}

instance : (volume : Measure (Mat n)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _

structure IsKernel (K : ℕ∞) (b : Mat n → ℂ) : Prop where
  smooth : ContDiff ℝ K b
  compact : HasCompactSupport b
  inside : tsupport b ⊆ invertibles n

theorem times_mem (a : g ∈ invertibles n) (b : h ∈ invertibles n) : times g h ∈ invertibles n := (Matrix.det_mul (.of g) (.of h)).trans_ne (mul_ne_zero a b)

theorem times_assoc (g h k : Mat n) : times (times g h) k = times g (times h k) := Matrix.mul_assoc (.of g) (.of h) (.of k)

@[fun_prop] theorem contDiff_times {k} : ContDiff ℝ k fun z : Mat n × Mat n => times z.1 z.2 := by unfold times; fun_prop

@[fun_prop] theorem continuous_times : Continuous fun z : Mat n × Mat n => times z.1 z.2 := (contDiff_times (k := 0)).continuous

theorem smooth_times (F : Weights n) (a : g ∈ invertibles n) (b : h ∈ invertibles n) : ContDiffAt ℝ ∞ (fun z : Mat n × Mat n => F (times z.1 z.2)) (g, h) :=
  (F.smooth (times_mem a b)).comp (g, h) contDiff_times.contDiffAt

theorem fderiv_times (F : Weights n) (a : g ∈ invertibles n) (b : h ∈ invertibles n) (v) :
    fderiv ℝ (fun z : Mat n × Mat n => F (times z.1 z.2)) (g, h) (v, 0) = fderiv ℝ F (times g h) (times v h) ∧
      fderiv ℝ (fun h => F (times g h)) h v = fderiv ℝ F (times g h) (times g v) := by
  have d := (smooth_times F a b).differentiableAt (by simp)
  refine ⟨Newton.fderiv_line d (F.diff (times_mem a b)) ?_, Newton.fderiv_line (d.comp (f := fun h => (g, h)) h (by fun_prop)) (F.diff (times_mem a b)) ?_⟩ <;>
    exact fun t => congrArg F (by ext; simp [times, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_left_comm])

namespace IsKernel

variable (k : IsKernel K b)
include k

theorem zero (m : h ∉ invertibles n) : b h = 0 := image_eq_zero_of_notMem_tsupport (mt (k.inside ·) m)

theorem congr {F G : Mat n → ℂ} (e : ∀ h ∈ invertibles n, F h = G h) (h) : b h * F h = b h * G h := by
  by_cases m : h ∈ invertibles n; exacts [by rw [e h m], by simp [k.zero m]]

theorem mono {L} (l : L ≤ K) : IsKernel L b := ⟨k.1.of_le (mod_cast l), k.2, k.3⟩

theorem mul (s : ∀ h ∈ invertibles n, ContDiffAt ℝ K c h) : IsKernel K fun h => b h * c h := by
  refine ⟨contDiff_iff_contDiffAt.2 fun h => ?_, k.compact.mul_right, tsupport_mul_subset_left.trans k.inside⟩
  by_cases m : h ∈ tsupport b
  · exact k.smooth.contDiffAt.mul (s h (k.inside m))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun _ e => by simp [e])

theorem integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Mat n → E} (f : ∀ h ∈ invertibles n, ContinuousAt F h) : Integrable fun h => b h • F h :=
  (ContinuousOn.integrableOn_compact k.compact fun h m => (k.smooth.continuous.continuousAt.smul (f h (k.inside m))).continuousWithinAt).integrable_of_forall_notMem_eq_zero
    fun h m => by simp [image_eq_zero_of_notMem_tsupport m]

variable {F : Mat n × Mat n → ℂ} (f : ∀ g ∈ invertibles n, ∀ h ∈ invertibles n, ContDiffAt ℝ ∞ F (g, h)) (m : g ∈ invertibles n)
include f m

theorem deriv_integral : DifferentiableAt ℝ (fun g => ∫ h, b h * F (g, h)) g ∧ ∀ v, fderiv ℝ (fun g => ∫ h, b h * F (g, h)) g v = ∫ h, b h * fderiv ℝ F (g, h) (v, 0) := by
  obtain ⟨S, near, sub, compact⟩ := local_compact_nhds (Capelli.isOpen_det.mem_nhds m)
  have cont (g a h b) := ((f g a h b).fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨C, le⟩ := (compact.prod k.compact).exists_bound_of_continuousOn (f := fderiv ℝ F) fun z m => (cont z.1 (sub m.1) z.2 (k.inside m.2)).continuousWithinAt
  have int (g a) := k.integrable fun h b => (f g a h b).continuousAt.comp (f := fun h => (g, h)) (by fun_prop)
  have int' := k.integrable fun h b => (cont g m h b).comp (f := fun h => (g, h)) (by fun_prop)
  have := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun g h => b h * F (g, h)) (F' := fun g h => (b h • fderiv ℝ F (g, h)).comp (.inl ℝ _ _))
    (bound := fun h => ‖b h‖ * C) near (eventually_of_mem near fun g a => (int g (sub a)).1) (int g m)
    ((continuous_id.clm_comp continuous_const).comp_aestronglyMeasurable int'.1) (.of_forall fun h g a => by
      grw [ContinuousLinearMap.opNorm_comp_le, ContinuousLinearMap.norm_inl_le_one, mul_one]
      rw [norm_smul]; obtain z | z := eq_or_ne (b h) 0
      exacts [by simp [z], mul_le_mul_of_nonneg_left (le (g, h) ⟨a, subset_tsupport b z⟩) (norm_nonneg _)])
    ((k.smooth.continuous.integrable_of_hasCompactSupport k.compact).norm.mul_const C)
    (.of_forall fun h g a => by
      by_cases i : h ∈ invertibles n
      · exact (((f g (sub a) h i).differentiableAt (by simp)).hasFDerivAt.const_mul (b h)).comp (f := fun g => (g, h)) g (hasFDerivAt_prodMk_left (𝕜 := ℝ) g h)
      · simp only [k.zero i, zero_mul]; exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) g).congr_fderiv (by ext1; simp))
  exact ⟨this.differentiableAt, fun v => this.fderiv ▸ ContinuousLinearMap.integral_apply
    (((ContinuousLinearMap.compL ℝ (Mat n) (Mat n × Mat n) ℂ).flip (.inl ℝ _ _)).integrable_comp int') v⟩

theorem smooth_integral : ContDiffAt ℝ ∞ (fun g => ∫ h, b h * F (g, h)) g := by
  refine ContDiffOn.contDiffAt (contDiffOn_infty.2 fun j => ?_) (Capelli.isOpen_det.mem_nhds m)
  induction j generalizing F with
  | zero => exact contDiffOn_zero.2 fun g m => (k.deriv_integral f m).1.continuousAt.continuousWithinAt
  | succ j ih =>
    exact contDiffOn_succ_of_fderiv_apply (fun g m => (k.deriv_integral f m).1.differentiableWithinAt) (by simp) fun v =>
      (ih (F := fun z => fderiv ℝ F z (v, 0)) fun g a h b => ((f g a h b).fderiv_right (by simp)).clm_apply contDiffAt_const).congr fun g m => by
        rw [fderivWithin_of_isOpen (s := invertibles n) Capelli.isOpen_det m, (k.deriv_integral f m).2]

omit f m

def conv (F : Weights n) : Weights n := .of (fun g => ∫ h, b h * F (times g h)) fun _ => k.smooth_integral (F := fun z => F (times z.1 z.2)) fun _ a _ => smooth_times F a

include m

theorem conv_apply (F : Weights n) : k.conv F g = ∫ h, b h * F (times g h) := Weights.of_apply m

theorem wirt_conv_eq_integral (F : Weights n) (e v) : wirtingerDeriv e (k.conv F) g v = ∫ h, b h * wirtingerDeriv e F (times g h) (times v h) := by
  have d (v) := ((k.deriv_integral (fun _ a _ => smooth_times F a) m).2 v).trans (congrArg _ (funext (k.congr fun _ b => (fderiv_times F m b v).1)))
  have i (v) : Integrable fun h => b h * fderiv ℝ F (times g h) (times v h) := k.integrable (E := ℂ) fun h b =>
    (((F.smooth (times_mem m b)).fderiv_right (m := 0) (by simp)).continuousAt.comp (f := fun h => times g h) (by fun_prop)).clm_apply (by fun_prop)
  rw [Newton.wirtingerDeriv_congr (eventually_of_mem (Capelli.isOpen_det.mem_nhds m) fun _ m => k.conv_apply m F), wirtingerDeriv, d, d, ← integral_smul,
    ← integral_sub (i _) ((i _).fun_smul _), ← integral_smul]
  congr 1; funext h
  rw [wirtingerDeriv, show times (Complex.I • v) h = Complex.I • times v h from Matrix.smul_mul Complex.I (Matrix.of v) (.of h)]; simp only [smul_eq_mul]; ring

omit m in
theorem left_conv (F : Weights n) (e i j) : Capelli.leftDer e i j (k.conv F) = k.conv (Capelli.leftDer e i j F) := Weights.ext fun g m => by
  rw [Capelli.leftDer_apply m, k.wirt_conv_eq_integral m, k.conv_apply m]
  refine congrArg _ (funext (k.congr fun h b => ?_))
  rw [Capelli.leftDer_apply (times_mem m b)]; congr 1; ext; simp [times, Capelli.leftField]

end IsKernel

end

end FormsAsCovers.Infinity.True.ResonantSeries
