import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Reg (U : Set E) : ℕ → ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], (E → F) → ℝ → Prop
  | 0, _, _, _, f, C => ∀ x ∈ U, ‖f x‖ ≤ C
  | k + 1, F, _, _, f, C => (∀ x ∈ U, ‖f x‖ ≤ C) ∧ ∃ f' : E → E →L[ℝ] F, (∀ x ∈ U, HasFDerivAt f (f' x) x) ∧ Reg U k f' C

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set E} {k : ℕ} {f g : E → F} {C D : ℝ} {x y : E}

theorem measurable_deriv [FiniteDimensional ℝ E] [CompleteSpace F] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → E → F}
    {f' : Ω → E →L[ℝ] F} (o : U ∈ 𝓝 x) (m : ∀ y ∈ U, AEStronglyMeasurable (f · y) μ) (d : ∀ w, HasFDerivAt (f w) (f' w) x) :
    AEStronglyMeasurable f' μ := by
  have one (v) : AEStronglyMeasurable (f' · v) μ := by
    have t : Tendsto (fun j : ℕ => x + (j : ℝ)⁻¹ • v) atTop (𝓝 x) := by
      simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v).const_add x
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually_mem o)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (j : ℕ) w => ((j + N : ℕ) : ℝ) • (f w (x + ((j + N : ℕ) : ℝ)⁻¹ • v) - f w x))
      (fun j => ((m _ (hN _ (by omega))).sub (m x (mem_of_mem_nhds o))).const_smul _) (.of_forall fun w => (d w).lim v ?_)
    simp only [Real.norm_natCast]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
  let b := Module.finBasis ℝ E
  have : f' = fun w => ∑ i, ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap (f' w (b i)) := by
    ext w v
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [this]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (one _)

namespace Reg

theorem le (h : Reg U k f C) : ∀ x ∈ U, ‖f x‖ ≤ C := by
  cases k
  exacts [h, h.1]

theorem mono (h : Reg U k f C) (l : C ≤ D) : Reg U k f D := by
  induction k generalizing F with
  | zero => exact fun x m => (h x m).trans l
  | succ k ih => obtain ⟨a, f', b, c⟩ := h; exact ⟨fun x m => (a x m).trans l, f', b, ih c⟩

theorem subset (h : Reg U k f C) (l : V ⊆ U) : Reg V k f C := by
  induction k generalizing F with
  | zero => exact fun x m => h x (l m)
  | succ k ih => obtain ⟨a, f', b, c⟩ := h; exact ⟨fun x m => a x (l m), f', fun x m => b x (l m), ih c⟩

theorem pred (h : Reg U (k + 1) f C) : Reg U k f C := by
  induction k generalizing F with
  | zero => exact h.1
  | succ k ih => obtain ⟨a, f', b, c⟩ := h; exact ⟨a, f', b, ih c⟩

theorem congr (h : Reg U k f C) (e : ∀ x, g x = f x) : Reg U k g C := funext e ▸ h

theorem congr_on (h : Reg U k f C) (o : IsOpen U) (e : EqOn g f U) : Reg U k g C := by
  cases k with
  | zero => exact fun x m => e m ▸ h x m
  | succ k =>
    obtain ⟨a, f', b, c⟩ := h
    exact ⟨fun x m => e m ▸ a x m, f', fun x m => (b x m).congr_of_eventuallyEq (e.eventuallyEq_of_mem (o.mem_nhds m)), c⟩

theorem add (h : Reg U k f C) (h' : Reg U k g D) : Reg U k (fun x => f x + g x) (C + D) := by
  induction k generalizing F with
  | zero => exact fun x m => norm_add_le_of_le (h x m) (h' x m)
  | succ k ih =>
    obtain ⟨a, f', b, c⟩ := h
    obtain ⟨a', g', b', c'⟩ := h'
    exact ⟨fun x m => norm_add_le_of_le (a x m) (a' x m), _, fun x m => (b x m).add (b' x m), ih c c'⟩

theorem smul (h : Reg U k f C) (r : ℝ) : Reg U k (fun x => r • f x) (|r| * C) := by
  induction k generalizing F with
  | zero => intro x m; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h x m) (abs_nonneg r)
  | succ k ih =>
    obtain ⟨a, f', b, c⟩ := h
    exact ⟨fun x m => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (a x m) (abs_nonneg r), _, fun x m => (b x m).const_smul r, ih c⟩

theorem sub (h : Reg U k f C) (h' : Reg U k g D) : Reg U k (fun x => f x - g x) (C + D) := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem zero (p : 0 ≤ C) : Reg U k (fun _ => (0 : F)) C := by
  induction k generalizing F with
  | zero => intro x _; simpa
  | succ k ih => exact ⟨fun _ _ => by simpa, fun _ => 0, fun _ _ => hasFDerivAt_const .., ih⟩

theorem of_iterated (s : ContDiff ℝ ∞ f) (h : ∀ j ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ C) : Reg U k f C := by
  induction k generalizing F with
  | zero => intro x m; simpa using h 0 le_rfl x m
  | succ k ih =>
    refine ⟨fun x m => by simpa using h 0 (by simp) x m, fderiv ℝ f, fun x _ => (s.differentiable (by simp) x).hasFDerivAt,
      ih (s.fderiv_right (by simp)) fun j l x m => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]; exact h _ (by omega) x m

theorem of_affine {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : X → F} (s : ContDiff ℝ ∞ Φ) (A : E →L[ℝ] X) (b : X)
    (h : ∀ j ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ j Φ (A x + b)‖ * ‖A‖ ^ j ≤ C) : Reg U k (fun x => Φ (A x + b)) C := by
  have t : ContDiff ℝ ∞ fun v => Φ (v + b) := s.comp (by fun_prop)
  refine of_iterated (t.comp A.contDiff) fun j l x m => le_trans ?_ (h j l x m)
  show ‖iteratedFDeriv ℝ j ((fun v => Φ (v + b)) ∘ A) x‖ ≤ _
  rw [A.iteratedFDeriv_comp_right t x (by simp), iteratedFDeriv_comp_add_right]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ j Φ (A x + b)) fun _ => A

theorem integral [FiniteDimensional ℝ E] [CompleteSpace F] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → E → F} {C : Ω → ℝ}
    (o : IsOpen U) (h : ∀ w, Reg U k (f w) (C w)) (i : Integrable C μ) (m : ∀ x ∈ U, AEStronglyMeasurable (f · x) μ) :
    Reg U k (fun x => ∫ w, f w x ∂μ) (∫ w, C w ∂μ) := by
  induction k generalizing F with
  | zero => exact fun x u => norm_integral_le_of_norm_le i (.of_forall fun w => h w x u)
  | succ k ih =>
    choose a f' b c using h
    have m' (x) (u : x ∈ U) := measurable_deriv (o.mem_nhds u) m (b · x u)
    refine ⟨fun x u => norm_integral_le_of_norm_le i (.of_forall (a · x u)), _, fun x u => ?_, ih c m'⟩
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x w => f w x) (F' := fun x w => f' w x) (o.mem_nhds u)
      (eventually_of_mem (o.mem_nhds u) m) (i.mono' (m x u) (.of_forall (a · x u))) (m' x u) (.of_forall fun w => (c w).le) i (.of_forall b)

theorem tsum [FiniteDimensional ℝ E] [CompleteSpace F] {ι : Type} [Countable ι] {f : ι → E → F} {C : ι → ℝ}
    (o : IsOpen U) (h : ∀ w, Reg U k (f w) (C w)) (i : Summable C) : Reg U k (fun x => ∑' w, f w x) (∑' w, C w) := by
  let _ : MeasurableSpace ι := ⊤
  have j : Integrable C Measure.count := integrable_count_iff.2 i.abs
  have := integral o h j fun _ _ => .of_discrete
  rw [integral_countable j] at this
  refine (this.mono (by simp)).congr_on o fun x u => ?_
  simp [integral_countable (j.mono' (f := (f · x)) .of_discrete (.of_forall fun w => (h w).le x u))]

theorem hasFDerivAt (h : Reg U (k + 1) f C) (u : x ∈ U) : HasFDerivAt f (fderiv ℝ f x) x :=
  let ⟨_, _, b, _⟩ := h; (b x u).differentiableAt.hasFDerivAt

theorem fderiv_le (h : Reg U (k + 1) f C) (u : x ∈ U) : ‖fderiv ℝ f x‖ ≤ C :=
  let ⟨_, _, b, c⟩ := h; (b x u).fderiv ▸ c.le x u

theorem contDiffAt (h : Reg U (k + 1) f C) (o : IsOpen U) (u : x ∈ U) : ContDiffAt ℝ k f x := by
  induction k generalizing F with
  | zero => exact contDiffAt_zero.2 ⟨U, o.mem_nhds u, fun y v => (h.hasFDerivAt v).continuousAt.continuousWithinAt⟩
  | succ k ih =>
    obtain ⟨-, f', b, c⟩ := h
    exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨f', ⟨U, o.mem_nhds u, b⟩, ih c⟩

theorem lipschitz (h : Reg U (k + 1) f C) (c : Convex ℝ U) (u : x ∈ U) (v : y ∈ U) : ‖f y - f x‖ ≤ C * ‖y - x‖ :=
  c.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun _ w => (h.hasFDerivAt w).hasFDerivWithinAt) (fun _ => h.fderiv_le) u v

theorem taylor (h : Reg U (k + 2) f C) (c : Convex ℝ U) (u : x ∈ U) (v : y ∈ U) : ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨a, f', b, r⟩ := h
  rw [(b x u).fderiv, sq, ← mul_assoc]
  exact (c.inter (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le' (fun z w => (b z w.1).hasFDerivWithinAt)
    (fun z w => (r.lipschitz c u w.1).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 w.2) ((norm_nonneg _).trans (a x u))))
    ⟨u, by simp⟩ ⟨v, mem_closedBall_iff_norm.2 le_rfl⟩

theorem cubic {f : E → ℝ} (h : Reg U 3 f C) (c : Convex ℝ U) (u : x ∈ U) :
    ∃ Q : E →L[ℝ] E →L[ℝ] ℝ, ∀ v, x + v ∈ U → |f (x + v) - f x - fderiv ℝ f x v - Q v v / 2| ≤ C * ‖v‖ ^ 3 := by
  obtain ⟨a, f', b, r⟩ := h
  have C0 := (norm_nonneg _).trans (a x u)
  refine ⟨fderiv ℝ f' x, fun v w => ?_⟩
  have mem {t : ℝ} (m : t ∈ Icc 0 1) : x + t • v ∈ U := c.add_smul_mem u w m
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C * ‖v‖ ^ 3)
    (f := fun t : ℝ => f (x + t • v) - t * f' x v - t ^ 2 * (fderiv ℝ f' x v v / 2))
    (f' := fun t => (f' (x + t • v) - f' x - fderiv ℝ f' x (x + t • v - x)) v) (fun t m => HasDerivAt.hasDerivWithinAt (by
      have d := ((b _ (mem m)).comp_hasDerivAt t (((hasDerivAt_id t).smul_const v).const_add x)).sub ((hasDerivAt_id t).mul_const (f' x v))
      refine (d.sub ((hasDerivAt_pow 2 t).mul_const _)).congr_deriv ?_
      simp; ring)) fun t m => (ContinuousLinearMap.le_of_opNorm_le _ (r.taylor c u (mem (Ico_subset_Icc_self m))) v).trans (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg m.1, pow_succ _ 2, ← mul_assoc]
      gcongr
      exacts [mul_nonneg m.1 (norm_nonneg _), mul_le_of_le_one_left (norm_nonneg _) m.2.le])
  rw [(b x u).fderiv]
  refine le_of_eq_of_le ?_ this
  simp only [Real.norm_eq_abs]; congr 1; simp; ring

theorem near_max {f : E → ℝ} (h : Reg U 3 f C) (c : Convex ℝ U) {η : ℝ} (p : 0 < η) (l : η ≤ 1) (s : closedBall x η ⊆ U)
    (top : ∀ y ∈ U, f y ≤ f x + C * η ^ 4) :
    ‖fderiv ℝ f x‖ ≤ 5 * C * η ∧ ∀ y ∈ U, f y ≤ f x + fderiv ℝ f x (y - x) + 5 * C * η * ‖y - x‖ ^ 2 := by
  have u := s (mem_closedBall_self p.le)
  have C0 := (norm_nonneg _).trans (h.le x u)
  have mem {v} (b : ‖v‖ ≤ η) : x + v ∈ U := s (by simpa)
  have sq : η ^ 2 ≤ η := by nlinarith
  have unit (v : E) (r : ℝ) (q : 0 < r) : v = 0 ∨ ∃ w : E, ‖w‖ = r ∧ v = (‖v‖ / r) • w := or_iff_not_imp_left.2 fun z =>
    ⟨(r / ‖v‖) • v, by simp [norm_smul, z, q.le], by simp [smul_smul, z, q.ne']⟩
  have up (v) : fderiv ℝ f x v ≤ 2 * C * η ^ 2 * ‖v‖ := by
    obtain rfl | ⟨w, n, e⟩ := unit v (η ^ 2) (by positivity)
    · simp
    have a := (abs_le.1 (h.taylor c u (mem (n ▸ sq)))).1
    rw [add_sub_cancel_left, n] at a
    have : fderiv ℝ f x w ≤ 2 * C * η ^ 4 := by linarith [top _ (mem (n ▸ sq))]
    conv_lhs => rw [e, map_smul]
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by field_simp)
  have low (v) : -fderiv ℝ f x v ≤ 2 * C * η ^ 2 * ‖v‖ := by simpa using up (-v)
  refine ⟨(ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => abs_le'.2 ⟨up v, low v⟩).trans (by nlinarith), fun y m => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = x + v := ⟨y - x, by simp⟩
  rw [add_sub_cancel_left]
  have far {v} (m : x + v ∈ U) (b : η ≤ ‖v‖) : f (x + v) ≤ f x + fderiv ℝ f x v + 3 * C * η * ‖v‖ ^ 2 := by
    have a : C * (η ^ 2 * η ^ 2) ≤ C * (η * ‖v‖ ^ 2) := by gcongr
    have b : C * η * ‖v‖ * η ≤ C * η * ‖v‖ * ‖v‖ := by gcongr
    linarith [top _ m, low v]
  obtain b | b := le_total η ‖v‖
  · linarith [far m b, show 0 ≤ C * η * ‖v‖ ^ 2 by positivity]
  obtain rfl | ⟨w, n, e⟩ := unit v η p
  · simp
  obtain ⟨Q, q⟩ := h.cubic c u
  have a := (abs_le.1 (q w (mem n.le))).1
  have a' := far (mem n.le) n.ge
  rw [n] at a a'
  have : Q v v ≤ 8 * C * η * ‖v‖ ^ 2 := calc
    _ = (‖v‖ / η) ^ 2 * Q w w := by conv_lhs => rw [e]
                                    simp; ring
    _ ≤ (‖v‖ / η) ^ 2 * (8 * C * η ^ 3) := by gcongr; linarith
    _ = _ := by field_simp
  linarith [(abs_le.1 (q v m)).2, show C * ‖v‖ ^ 2 * ‖v‖ ≤ C * ‖v‖ ^ 2 * η by gcongr]

end Reg

structure Capped (U : Set E) (x : E) (f : E → ℝ) (C : ℝ) : Prop where
  low : -C ≤ f x
  le : ∀ y ∈ U, f y ≤ C
  out : ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ C ∧ ∀ y ∈ U, f y ≤ f x + ℓ (y - x) + C * ‖y - x‖ ^ 2

theorem Reg.capped {f : E → ℝ} (h : Reg U 3 f C) (c : Convex ℝ U) (u : x ∈ U) : Capped U x f C :=
  ⟨(abs_le.1 (h.le x u)).1, fun y v => (abs_le.1 (h.le y v)).2, _, h.fderiv_le u, fun y v => by linarith [(abs_le.1 (h.taylor c u v)).2]⟩

namespace Capped

variable {f g : E → ℝ}

theorem mono (h : Capped U x f C) (l : C ≤ D) (s : V ⊆ U) : Capped V x f D :=
  let ⟨ℓ, a, b⟩ := h.out
  ⟨by linarith [h.low], fun y m => (h.le y (s m)).trans l, ℓ, a.trans l, fun y m => (b y (s m)).trans (by gcongr)⟩

theorem add (h : Capped U x f C) (k : Capped U x g D) : Capped U x (fun y => f y + g y) (C + D) :=
  let ⟨ℓ, a, b⟩ := h.out
  let ⟨ℓ', a', b'⟩ := k.out
  ⟨by linarith [h.low, k.low], fun y m => add_le_add (h.le y m) (k.le y m), ℓ + ℓ', norm_add_le_of_le a a', fun y m => by
    show _ ≤ _ + (ℓ _ + ℓ' _) + _; linarith [b y m, b' y m]⟩

theorem congr (h : Capped U x f C) (u : x ∈ U) (e : ∀ y ∈ U, g y = f y) : Capped U x g C :=
  let ⟨ℓ, a, b⟩ := h.out
  ⟨e x u ▸ h.low, fun y m => e y m ▸ h.le y m, ℓ, a, fun y m => by rw [e x u, e y m]; exact b y m⟩

end Capped

end FormsAsCovers.Infinity.Polar
