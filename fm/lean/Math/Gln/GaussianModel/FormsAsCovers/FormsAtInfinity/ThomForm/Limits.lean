import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.BoundedFamilies
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.Convolution
import Mathlib.Analysis.Calculus.SmoothSeries

namespace FormsAsCovers.Infinity.Thom

open Topology Filter Set Newton MeasureTheory Metric
open scoped ContDiff

variable {ι X E Ω : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] [MeasurableSpace Ω] {U : Set X} {w : ι → ℝ} {n : ℕ}

namespace Bdd

theorem le {F : ι → X → E} (h : Bdd U w F) {x} (hx : x ∈ U) : ∃ C ≥ 0, ∀ i, ‖F i x‖ ≤ C * |w i| := by
  simpa using h.base.le {x} isCompact_singleton (by simpa)

theorem fderiv_le {F : ι → X → E} (h : Bdd U w F) {K} (c : IsCompact K) (s : K ⊆ U) :
    ∃ C, ∀ i, ∀ x ∈ K, ‖fderiv ℝ (F i) x‖ ≤ C * |w i| := by
  let e := Module.finBasis ℝ X
  obtain ⟨D, -, d⟩ := e.exists_opNorm_le (F := E)
  choose C p l using fun a => (h.der (e a)).base.le K c s
  refine ⟨D * ∑ a, C a, fun i x hx => mul_assoc D _ _ ▸ d
    (mul_nonneg (Finset.sum_nonneg fun a _ => p a) (abs_nonneg _)) fun a => (l a i x hx).trans ?_⟩
  gcongr
  exact Finset.single_le_sum (fun a _ => p a) (Finset.mem_univ a)

section Series

variable {c : ℕ → ℝ} {F : ι × ℕ → X → E} (h : Bdd U (fun a => w a.1 * c a.2) F) (s : Summable c)
include h s

theorem summable (i) {x} (hx : x ∈ U) : Summable fun k => F (i, k) x := by
  obtain ⟨C, -, l⟩ := h.le hx
  exact ((s.mul_left (w i)).abs.mul_left C).of_norm_bounded fun k => l (i, k)

theorem deriv_tsum (i) {x} (hx : x ∈ U) : DifferentiableAt ℝ (fun y => ∑' k, F (i, k) y) x ∧
    ∀ v, fderiv ℝ (fun y => ∑' k, F (i, k) y) x v = ∑' k, fderiv ℝ (F (i, k)) x v := by
  obtain ⟨r, p, u⟩ := nhds_basis_closedBall.mem_iff.1 (h.base.isOpen.mem_nhds hx)
  obtain ⟨C, l⟩ := h.fderiv_le (isCompact_closedBall x r) u
  have t := (s.mul_left (w i)).abs.mul_left C
  have d := hasFDerivAt_tsum_of_isPreconnected (f := fun k => F (i, k)) t isOpen_ball (convex_ball x r).isPreconnected
    (fun k y hy => (h.base.diff (i, k) (u (ball_subset_closedBall hy))).hasFDerivAt)
    (fun k y hy => l (i, k) y (ball_subset_closedBall hy)) (mem_ball_self p) (h.summable s i hx) (mem_ball_self p)
  refine ⟨d.differentiableAt, fun v => ?_⟩
  rw [d.fderiv]
  exact (ContinuousLinearMap.apply ℝ E v).map_tsum (t.of_norm_bounded fun k => l (i, k) x (mem_closedBall_self p.le))

theorem tsum : Bdd U w fun i x => ∑' k, F (i, k) x := by
  have o := h.base.isOpen
  refine coind (fun (F : {F : ι × ℕ → X → E // Bdd U (fun a => w a.1 * c a.2) F}) i x => ∑' k, F.1 (i, k) x) ?_
    (fun F v => ⟨⟨_, F.2.der v⟩, fun i _ hx => (F.2.deriv_tsum s i hx).2 v⟩) ⟨F, h⟩
  clear h
  rintro ⟨F, h⟩
  refine ⟨o, fun i x hx => (contDiffOn_infty.2 fun j => ?_).contDiffAt (o.mem_nhds hx), fun K k u => ?_⟩
  · dsimp only
    induction j generalizing F with
    | zero => exact contDiffOn_zero.2 fun x hx => (h.deriv_tsum s i hx).1.continuousAt.continuousWithinAt
    | succ j ih =>
      rw [Nat.cast_succ]
      exact contDiffOn_succ_of_fderiv_apply (fun x hx => (h.deriv_tsum s i hx).1.differentiableWithinAt) (by simp)
        fun v => (ih _ (h.der v)).congr fun x hx => by rw [fderivWithin_of_isOpen o hx, (h.deriv_tsum s i hx).2]
  · obtain ⟨C, p, l⟩ := h.base.le K k u
    refine ⟨C * ∑' k, |c k|, by positivity, fun i x hx => ?_⟩
    exact tsum_of_norm_bounded ((s.abs.hasSum.mul_left C).mul_right |w i|) fun k =>
      (l (i, k) x hx).trans_eq (by rw [abs_mul]; ring)

end Series

theorem kernel (k : Kernel n Ω) {r : ℝ} (b : ∀ a, k.φ a ≠ 0 → ‖k.pos a‖ ≤ r) {F : ι → X × Flat n → E}
    (f : ∀ i (z : X × Flat n), z.1 ∈ U → ContDiffAt ℝ ∞ (F i) z)
    (h : Bdd U (fun a : ι × closedBall (0 : Flat n) r => w a.1) fun a x => F a.1 (x, a.2)) :
    Bdd U w fun i x => ∫ a, k.φ a • F i (x, k.pos a) ∂k.μ := by
  have o := h.base.isOpen
  refine coind (fun (F : {F : ι → X × Flat n → E // (∀ i (z : X × Flat n), z.1 ∈ U → ContDiffAt ℝ ∞ (F i) z) ∧
    Bdd U (fun a : ι × closedBall (0 : Flat n) r => w a.1) fun a x => F a.1 (x, a.2)}) i x =>
    ∫ a, k.φ a • F.1 i (x, k.pos a) ∂k.μ) ?_ ?_ ⟨F, f, h⟩ <;> clear f h <;> rintro ⟨F, f, h⟩
  · refine ⟨o, fun i x hx => k.contDiffAt_integral o (f i) hx, fun K c s => ?_⟩
    obtain ⟨C, p, l⟩ := h.base.le K c s
    refine ⟨(∫ a, ‖k.φ a‖ ∂k.μ) * C, by positivity, fun i x hx => ?_⟩
    rw [mul_assoc, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (k.integrable.norm.mul_const _) (.of_forall fun a =>
      Kernel.norm_smul_le fun z => l (i, ⟨k.pos a, by simpa using b a z⟩) x hx)
  · refine fun v => ⟨⟨fun i z => fderiv ℝ (F i) z (v, 0),
      fun i z hz => ((f i z hz).fderiv_right (by simp)).clm_apply contDiffAt_const, (h.der v).congr fun a x hx => ?_⟩,
      fun i x hx => (k.deriv_integral o (f i) hx).2 v⟩
    have := (((f a.1 (x, a.2) hx).differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (a.2 : Flat n))).fderiv
    exact (DFunLike.congr_fun this v).symm

end Bdd

noncomputable def ballKernel (n : ℕ) (r : ℝ) : Kernel n (Flat n) where
  μ := volume
  φ := (closedBall 0 r).indicator 1
  pos := id
  finite := inferInstance
  integrable := (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).integrable_indicator
    measurableSet_closedBall
  measurable := measurable_id
  bounded := ⟨r, fun _ h => by simpa using mem_of_indicator_ne_zero h⟩

theorem ballKernel_smul {r : ℝ} {F : Flat n → E} (h : ∀ v, r < ‖v‖ → F v = 0) (v) :
    (ballKernel n r).φ v • F ((ballKernel n r).pos v) = F v := by
  rcases le_or_gt ‖v‖ r with l | l
  · simp [ballKernel, l]
  · simp [ballKernel, h v l]

structure Compactly (U : Set X) (w : ι → ℝ) (r : ℝ) (F : ι → X × Flat n → E) : Prop where
  isOpen : IsOpen U
  bdd : Bdd (Prod.fst ⁻¹' U) w F
  zero (i) : ∀ x ∈ U, ∀ v, r < ‖v‖ → F i (x, v) = 0

namespace Compactly

variable {r : ℝ} {F : ι → X × Flat n → E} (h : Compactly U w r F)
include h

theorem der (u) : Compactly U w r fun i z => fderiv ℝ (F i) z u := by
  refine ⟨h.isOpen, h.bdd.der u, fun i x hx v l => ?_⟩
  have : F i =ᶠ[𝓝 (x, v)] fun _ => 0 := eventually_of_mem
    ((h.isOpen.prod (isOpen_lt continuous_const continuous_norm)).mem_nhds ⟨hx, l⟩) fun z m => h.zero i z.1 m.1 z.2 m.2
  simp [this.fderiv_eq]

theorem integrable (i) {x} (hx : x ∈ U) : Integrable fun v => F i (x, v) :=
  ((ballKernel n r).integrable_smul (F := fun v => F i (x, v)) (continuous_iff_continuousAt.2 fun v =>
    (h.bdd.base.smooth i (x, v) hx).continuousAt.comp (by fun_prop))).congr (.of_forall (ballKernel_smul (h.zero i x hx)))

theorem eq (i) {x} (hx : x ∈ U) :
    ∫ v, F i (x, v) = ∫ v, (ballKernel n r).φ v • F i (x, (ballKernel n r).pos v) ∂(ballKernel n r).μ :=
  integral_congr_ae (.of_forall fun v => (ballKernel_smul (h.zero i x hx) v).symm)

theorem deriv (i) {x} (hx : x ∈ U) (u) :
    fderiv ℝ (fun y => ∫ v, F i (y, v)) x u = ∫ v, fderiv ℝ (F i) (x, v) (u, 0) := by
  rw [(h.der (u, 0)).eq i hx, EventuallyEq.fderiv_eq (eventually_of_mem (h.isOpen.mem_nhds hx) fun y => h.eq i)]
  exact ((ballKernel n r).deriv_integral h.isOpen (h.bdd.base.smooth i) hx).2 u

theorem integral : Bdd U w fun i x => ∫ v, F i (x, v) := by
  have b := (h.bdd.reindex Prod.fst).move (Φ := Prod.swap) (t := fun a : ι × closedBall (0 : Flat n) r => a.2.1) isOpen_univ
    h.isOpen (fun _ _ => contDiffAt_snd.prodMk contDiffAt_fst) (fun _ m => m.2) (isCompact_closedBall 0 r) (subset_univ _)
    fun a => a.2.2
  exact (Bdd.kernel (U := U) (w := w) (F := F) (ballKernel n r) (r := r)
    (fun _ h => by simpa [ballKernel] using mem_of_indicator_ne_zero h) h.bdd.base.smooth b).congr fun i _ => h.eq i

end Compactly

end FormsAsCovers.Infinity.Thom
