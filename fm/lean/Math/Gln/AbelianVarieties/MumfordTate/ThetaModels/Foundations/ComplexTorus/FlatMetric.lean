import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ComplexTorus.Basic
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ComplexTorus.Smoothing

section
open Abc.Holomorphic
namespace Abc.ComplexTorus

open MeasureTheory Metric Filter Topology Complex Matrix
variable {g : ℕ} {ρ f f' : (Fin g → ℂ) → ℝ} {r : ℝ} {x : Fin g → ℂ}

def PluriharmonicAt (f : (Fin g → ℂ) → ℝ) (x : Fin g → ℂ) : Prop :=
  ∃ F : (Fin g → ℂ) → ℂ, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ F y ∧ f y = (F y).re

noncomputable def secondDerivative (f : (Fin g → ℂ) → ℝ) (x v w : Fin g → ℂ) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y w) x v

noncomputable def leviForm (f : (Fin g → ℂ) → ℝ) (x v w : Fin g → ℂ) : ℝ :=
  secondDerivative f x v w + secondDerivative f x (Complex.I • v) (Complex.I • w)

theorem analyticAt_of_eventually_differentiableAt {F : (Fin g → ℂ) → ℂ} (h : ∀ᶠ y in 𝓝 x,
    DifferentiableAt ℂ F y) : AnalyticAt ℂ F x := by
  obtain ⟨U, u1, u2, u3⟩ := _root_.eventually_nhds_iff.1 h
  exact analyticOnNhd_of_differentiableOn u2 (fun y hy => (u1 y hy).differentiableWithinAt) x u3

theorem PluriharmonicAt.contDiffAt (h : PluriharmonicAt f x) : ContDiffAt ℝ (⊤ : ℕ∞) f x := by
  obtain ⟨F, h⟩ := h
  exact (reCLM.contDiff.contDiffAt.comp x
    ((analyticAt_of_eventually_differentiableAt (h.mono fun _ k =>
      k.1)).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
      (h.mono fun _ k => k.2)

theorem exists_contDiff_hasCompactSupport_eqOn_ball {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞)) {a b : ℝ}
    (ha : 0 < a) (hb : a < b)
    (h : ∀ y ∈ ball x b, ContDiffAt ℝ n f y) :
    ∃ f', ContDiff ℝ n f' ∧ HasCompactSupport f' ∧ ∀ y ∈ ball x a, f' y = f y := by
  let χ : ContDiffBump x := ⟨a, (a + b) / 2, ha, by linarith⟩
  refine ⟨fun y => χ y * f y, contDiff_iff_contDiffAt.2 fun y => ?_, χ.hasCompactSupport.mul_right,
    fun y hy => by simp [χ.one_of_mem_closedBall (ball_subset_closedBall hy)]⟩
  by_cases k : y ∈ ball x b
  · exact ((χ.contDiff (n := ⊤)).of_le hn).contDiffAt.mul (h y k)
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_closedBall (x := x) (ε := (a + b) / 2)).isOpen_compl.mem_nhds
      fun e => k (closedBall_subset_ball (by linarith) e)] with z hz
    rw [χ.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 hz)).le, zero_mul]

theorem exists_continuous_hasCompactSupport_eqOn_ball {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (h : ContinuousOn f (ball x b)) :
    ∃ f', Continuous f' ∧ HasCompactSupport f' ∧ ∀ y ∈ ball x a, f' y = f y := by
  obtain ⟨f', a, b⟩ :=
    exists_contDiff_hasCompactSupport_eqOn_ball (n := 0) zero_le ha hb fun y hy =>
    (contDiffOn_zero.2 h).contDiffAt (isOpen_ball.mem_nhds hy)
  exact ⟨f', a.continuous, b⟩

theorem IsSmoothingKernel.average_eq_self (h : IsSmoothingKernel ρ r) (hr : 0 < r)
    (k : ∀ y ∈ ball x (2 * r), PluriharmonicAt f y) : smoothing ρ f x = f x := by
  obtain ⟨u, u1, u2, u3⟩ := exists_contDiff_hasCompactSupport_eqOn_ball le_rfl hr (by
    linarith : r < 2 * r) fun y hy => (k y hy).contDiffAt
  have uc := u1.continuous
  have mem : ∀ t : Fin g → ℂ, ‖t‖ < r → ∀ c : ℂ, ‖c‖ ≤ 1 → x - c • t ∈ ball x r :=
    fun t ht c hc => by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt ht
  have rot : ∀ c : ℂ, ‖c‖ = 1 → ∫ t, ρ t * u (x - c • t) = smoothing ρ u x := fun c hc => by
    let e := rotation ⟨c, mem_sphere_zero_iff_norm.2 hc⟩
    have m := measurePreserving_pi (fun _ : Fin g => (volume : Measure ℂ)) (fun _ => volume)
      fun _ => e.measurePreserving
    have := m.integral_comp (Homeomorph.piCongrRight fun _ => e.toHomeomorph).measurableEmbedding
      fun t => ρ t * u (x - t)
    refine Eq.trans (congrArg (integral _) (funext fun t => ?_)) this
    rw [← h.rot c t hc]
    rfl
  obtain ⟨C, hC⟩ := uc.bounded_above_of_compact_support u2
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc 0 (2 * Real.pi))) :=
    by unfold Set.uIoc; infer_instance
  have sw := intervalIntegral_integral_swap (μ := volume) (a := 0) (b := 2 * Real.pi)
    (f := fun θ t => ρ t * u (x - circleMap 0 1 θ • t))
    (((h.integrable_mul (f := fun _ => C) continuous_const).comp_snd _).mono'
      (by have := h.sm.continuous
          exact Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
      (.of_forall fun p => by
        rw [Function.uncurry, norm_mul, Real.norm_of_nonneg (h.nn _)]
        exact mul_le_mul_of_nonneg_left (hC _) (h.nn _)))
  have ci : ∀ t, ∫ θ in (0 : ℝ)..2 * Real.pi, ρ t * u (x - circleMap 0 1 θ • t) =
      ρ t * (2 * Real.pi * f x) := fun t => by
    rcases le_or_gt r ‖t‖ with e | e
    · simp [h.out t e]
    have : InnerProductSpace.HarmonicOnNhd (fun c : ℂ => u (x - c • t)) (closedBall 0 |1|) :=
      fun c hc => by
        have m := mem t e c (by simpa using hc)
        obtain ⟨F, hF⟩ := k _ (ball_subset_ball (by linarith) m)
        have a : AnalyticAt ℂ (fun c : ℂ => x - c • t) c := by fun_prop
        refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2
          ((analyticAt_of_eventually_differentiableAt (hF.mono fun _ k =>
            k.1)).fun_comp_of_eq a rfl).harmonicAt_re
        filter_upwards [a.continuousAt.eventually hF,
          a.continuousAt.eventually (isOpen_ball.mem_nhds m)] with z a b
        rw [u3 _ b, a.2]
    have := this.circleAverage_eq
    rw [Real.circleAverage, zero_smul, sub_zero, u3 x (mem_ball_self hr), smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at this
    rw [intervalIntegral.integral_const_mul, this]
  simp only [ci, rot _ (by simp : ‖circleMap 0 1 _‖ = 1), intervalIntegral.integral_const,
    integral_mul_const, h.one, one_mul, sub_zero, smul_eq_mul] at sw
  rw [← mul_left_cancel₀ Real.two_pi_pos.ne' sw]
  exact h.average_congr fun t ht => (u3 _ (by simpa using mem t ht 1 (by simp))).symm

theorem secondDerivative_eq_fderiv_fderiv (h : ContDiffAt ℝ (⊤ : ℕ∞) f x) (v w) :
    secondDerivative f x v w = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [secondDerivative, fderiv_clm_apply ((h.fderiv_right (m := 1) (by norm_cast)).differentiableAt
    one_ne_zero) (differentiableAt_const _)]
  simp

theorem leviForm_congr_translate {l : Fin g → ℂ} (h : ∀ᶠ y in 𝓝 x, f (y + l) = f' y) (v w) :
    leviForm f (x + l) v w = leviForm f' x v w := by
  have : ∀ v w, secondDerivative f (x + l) v w = secondDerivative f' x v w := fun v w => by
    rw [secondDerivative, secondDerivative, ← fderiv_comp_add_right]
    refine congrArg (fun L : (Fin g → ℂ) →L[ℝ] ℝ => L v) (EventuallyEq.fderiv_eq ?_)
    filter_upwards [EventuallyEq.fderiv (𝕜 := ℝ) h] with y hy
    rw [← hy, fderiv_comp_add_right]
  rw [leviForm, leviForm, this, this]

theorem leviForm_add (h : ContDiffAt ℝ (⊤ : ℕ∞) f x) (h' : ContDiffAt ℝ (⊤ : ℕ∞) f' x) (v w) :
    leviForm (fun y => f y + f' y) x v w = leviForm f x v w + leviForm f' x v w := by
  have d : ∀ {f : (Fin g → ℂ) → ℝ}, ContDiffAt ℝ (⊤ : ℕ∞) f x →
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧
      ∀ w, DifferentiableAt ℝ (fun y => fderiv ℝ f y w) x := fun h =>
    ⟨((h.of_le (m := 1) (by norm_cast)).eventually (by simp)).mono
      fun _ k => k.differentiableAt one_ne_zero, fun w => ((h.fderiv_right (m := 1)
        (by norm_cast)).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const _)⟩
  have : ∀ v w, secondDerivative (fun y =>
    f y + f' y) x v w = secondDerivative f x v w + secondDerivative f' x v w := fun v w => by
    rw [secondDerivative, secondDerivative, secondDerivative, ← _root_.add_apply,
      ← fderiv_fun_add ((d h).2 w) ((d h').2 w)]
    refine congrArg (fun L : (Fin g → ℂ) →L[ℝ] ℝ => L v) (EventuallyEq.fderiv_eq ?_)
    filter_upwards [(d h).1, (d h').1] with y a b
    rw [fderiv_fun_add a b, _root_.add_apply]
  rw [leviForm, leviForm, leviForm, this, this]
  ring

theorem PluriharmonicAt.leviForm_eq_zero (h : PluriharmonicAt f x) (v w) :
    leviForm f x v w = 0 := by
  obtain ⟨F, h⟩ := h
  have a := analyticAt_of_eventually_differentiableAt (h.mono fun _ k => k.1)
  have : ∀ v w, secondDerivative f x v w = (fderiv ℂ (fderiv ℂ F) x v w).re := fun v w => by
    have e : (fun y => fderiv ℝ f y w) =ᶠ[𝓝 x] fun y => (fderiv ℂ F y w).re := by
      filter_upwards [h.eventually_nhds] with y hy
      rw [EventuallyEq.fderiv_eq (hy.mono fun _ k => k.2)]
      exact congrArg (· w) (reCLM.hasFDerivAt.comp y
        (hy.self_of_nhds.1.hasFDerivAt.restrictScalars ℝ)).fderiv
    rw [secondDerivative, e.fderiv_eq]
    refine (congrArg (· v) (reCLM.hasFDerivAt.comp x
      ((a.fderiv.differentiableAt.hasFDerivAt.clm_apply
      (hasFDerivAt_const w x)).restrictScalars ℝ)).fderiv).trans ?_
    simp
  simp [leviForm, this]

theorem continuous_leviForm (h : ContDiff ℝ (⊤ : ℕ∞) f) (v w) :
    Continuous fun x => leviForm f x v w := by
  have : ∀ v w, Continuous fun x => secondDerivative f x v w := fun v w =>
    (((h.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  exact (this _ _).add (this _ _)

theorem IsSmoothingKernel.leviForm_average (h : IsSmoothingKernel ρ r) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (x v w) :
    leviForm (smoothing ρ f) x v w = smoothing ρ (fun y => leviForm f y v w) x := by
  have d : ∀ {f : (Fin g → ℂ) → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f → ∀ x w,
      fderiv ℝ (smoothing ρ f) x w = smoothing ρ (fun y => fderiv ℝ f y w) x := fun hf hc x w =>
    (congrArg (· w) (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      h.sm.continuous.locallyIntegrable hf x).fderiv).trans
      (convolution_precompR_apply _ h.sm.continuous.locallyIntegrable (hc.fderiv ℝ)
        (hf.continuous_fderiv one_ne_zero) x w)
  have c : ∀ w, ContDiff ℝ 1 fun y => fderiv ℝ f y w := fun w =>
    (hf.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const
  have : ∀ v w, secondDerivative (smoothing ρ f) x v w = smoothing ρ (fun y =>
    secondDerivative f y v w) x := fun v w => by
    simp only [secondDerivative, d (hf.of_le (by norm_cast)) hc]
    exact d (c w) (hc.fderiv_apply ℝ w) x v
  rw [leviForm, this, this, ← h.average_add]
  · rfl
  all_goals exact ((c _).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem fderiv_fderiv_comm (h : ContDiffAt ℝ (⊤ : ℕ∞) f x) (v w) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  (h.isSymmSndFDerivAt (by simp)).eq v w

theorem pluriharmonic_of_leviForm_eq_zero (hr : 0 < r) (h : ∀ y ∈ ball x r,
    ContDiffAt ℝ (⊤ : ℕ∞) f y)
    (k : ∀ y ∈ ball x r, ∀ v w, leviForm f y v w = 0) : PluriharmonicAt f x := by
  let J : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := (-Complex.I) • ContinuousLinearMap.id ℝ _
  have d : ∀ y ∈ ball x r, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun y hy =>
    (((h y hy).fderiv_right (m := 1) (by norm_cast)).differentiableAt
      one_ne_zero).hasFDerivAt
  have d' := fun y hy => (d y hy).clm_comp (hasFDerivAt_const J y)
  obtain ⟨u, hu⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    (ω := fun y => (fderiv ℝ f y).comp J)
    (fun y hy => (d' y hy).differentiableAt.differentiableWithinAt) fun y hy v w => by
      have := k y hy (Complex.I • v) w
      rw [leviForm, secondDerivative_eq_fderiv_fderiv (h y hy),
        secondDerivative_eq_fderiv_fderiv (h y hy), smul_smul, I_mul_I, neg_one_smul,
        fderiv_fderiv_comm (h y hy)] at this
      rw [(d' y hy).fderiv]
      simp only [map_neg, _root_.neg_apply] at this
      simp [J]
      linarith
  refine ⟨fun y => f y + Complex.I * u y, ?_⟩
  filter_upwards [ball_mem_nhds x hr] with y hy
  refine ⟨?_, by simp⟩
  have := (ofRealCLM.hasFDerivAt.comp y ((h y hy).differentiableAt (by simp)).hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp y (hu y hy)).const_mul Complex.I)
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := StrongDual.extendRCLike (fderiv ℝ f y)) this
    ?_).differentiableAt
  ext v : 1
  simp [J, StrongDual.extendRCLike_apply, sub_eq_add_neg]

theorem exists_hermitian_leviForm_eq (B : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) →L[ℝ] ℝ) (h₁ : ∀ v w,
    B v w = B w v)
    (h₂ : ∀ v w, B (Complex.I • v) (Complex.I • w) = B v w) :
      ∃ H : Matrix (Fin g) (Fin g) ℂ, H.IsHermitian ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun z => -(Real.pi / 2 * (hermitianForm H z z).re)) ∧
      ∀ y v w, leviForm (fun z => -(Real.pi / 2 * (hermitianForm H z z).re)) y v w = -B v w := by
  have h₃ : ∀ v w, B (Complex.I • v) w = -B v (Complex.I • w) := fun v w => by
    rw [← h₂, smul_smul, I_mul_I, neg_one_smul, map_neg, _root_.neg_apply]
  let e : Fin g → Fin g → ℂ := fun i => Pi.single i 1
  let H : Matrix (Fin g) (Fin g) ℂ := .of fun j k =>
    (2 * Real.pi : ℝ)⁻¹ • ((B (e k) (e j) : ℂ) + Complex.I * B (e k) (Complex.I • e j))
  have k : ∀ z, -(Real.pi / 2 * (hermitianForm H z z).re) = -(1 / 4) * B z z := fun z => by
    have ez : z = ∑ i, ((z i).re • e i + (z i).im • Complex.I • e i) := by
      funext j
      simp [e, Pi.single_apply, Finset.sum_add_distrib]
    have : (hermitianForm H z z).re = (2 * Real.pi)⁻¹ * B z z := by
      conv_rhs => rw [ez]
      simp only [hermitianForm, dotProduct, mulVec, map_sum, _root_.sum_apply, Finset.mul_sum,
        re_sum,
        map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h₂, h₃ (e _) (e _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [H]
      ring
    rw [this]
    field_simp
    ring
  refine ⟨H, ?_, ?_, fun y v w => ?_⟩
  · ext j k
    have := h₃ (e k) (e j)
    rw [h₁] at this
    simp [H, this, h₁ (e k) (e j)]
  · simp only [k]
    exact contDiff_const.mul (B.contDiff.clm_apply contDiff_id)
  · have d : ∀ y w, fderiv ℝ (fun z => -(1 / 4) * B z z) y w = -(1 / 2) * B y w := fun y w => by
      erw [((B.hasFDerivAt.clm_apply (hasFDerivAt_id y)).const_mul (-(1 / 4))).fderiv]
      simp [h₁ w y]
      ring
    have : ∀ v w, secondDerivative (fun z => -(1 / 4) * B z z) y v w = -(1 / 2) * B v w :=
      fun v w => by
      simp only [secondDerivative, d]
      rw [((B.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).const_mul (-(1 / 2))).fderiv]
      simp
    simp only [k, leviForm, this, h₂]
    ring

end Abc.ComplexTorus

end

section
open Abc.AbelianVariety Abc.Galois Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
open Metric

theorem PluriharmonicAt.congr {f f' : (Fin g → ℂ) → ℝ} {x} (h : PluriharmonicAt f x)
    (k : ∀ᶠ y in 𝓝 x, f' y = f y) :
    PluriharmonicAt f' x := h.imp fun _ h => (h.and k).mono fun _ a => ⟨a.1.1, a.2.trans a.1.2⟩

theorem PluriharmonicAt.add {f f' : (Fin g → ℂ) → ℝ} {x} (h : PluriharmonicAt f x)
    (k : PluriharmonicAt f' x) :
    PluriharmonicAt (fun y => f y + f' y) x := by
  obtain ⟨F, h⟩ := h
  obtain ⟨G, k⟩ := k
  exact ⟨F + G, (h.and k).mono fun _ a => ⟨a.1.1.add a.2.1, by simp [a.1.2, a.2.2]⟩⟩

theorem exists_norm_sub_lattice_le (k : IsFullLattice Λ) : ∃ D : ℝ, ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ D := by
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := k.1
  have : IsZLattice ℝ L := ⟨k.2⟩
  obtain ⟨D, hD⟩ := (IsZLattice.isCompact_range_of_periodic L (infDist · (Λ : Set (Fin g → ℂ)))
    (continuous_infDist_pt _) fun z w hw => by
      have := infDist_image (Isometry.of_dist_eq fun a b => dist_add_right a b w) (x := z)
        (t := (Λ : Set (Fin g → ℂ)))
      rwa [show (fun a => a + w) '' (Λ : Set (Fin g → ℂ)) = Λ from Set.ext fun y =>
        ⟨fun ⟨a, ha, e⟩ => e ▸ add_mem ha hw, fun hy => ⟨y - w, sub_mem hy hw, sub_add_cancel _ _⟩⟩]
        at this).bddAbove
  refine ⟨D + 1, fun x => ?_⟩
  obtain ⟨l, l1, l2⟩ := (infDist_lt_iff ⟨0, Λ.zero_mem⟩).1 ((hD ⟨x, rfl⟩).trans_lt (lt_add_one D))
  exact ⟨l, l1, (dist_eq_norm x l ▸ l2).le⟩

theorem pluriharmonic_metric_sub {φ} (h : IsCartierData Λ R) (m : IsBundleMetric Λ R φ)
    {W q W' q' l z} (a : R W q) (a' : R W' q')
    (hl : l ∈ Λ) (hz : z ∈ W) (hz' : z + l ∈ W') :
    PluriharmonicAt (fun y => φ W' q' (y + l) - φ W q y) z := by
  have b := h.per l hl _ _ a'
  obtain ⟨c, c1, c2⟩ := h.rel _ _ _ _ a b
  obtain ⟨d, d1, d2⟩ := h.rel _ _ _ _ b a
  rw [Set.inter_comm] at d1 d2
  have o := (h.hol _ _ a).1.inter (h.hol _ _ b).1
  have k : ∀ y ∈ W ∩ (· + l) ⁻¹' W', c y ≠ 0 ∧ φ W' q' (y + l) - φ W q y = Real.log ‖c y‖ :=
    fun y hy => by
      have n := o.mem_nhds hy
      have fr := ((h.hol _ _ a).2.2 y hy.1).and_eventually n
      have t1 := (c1.continuousOn.continuousAt n).tendsto
      have e1 : d y * c y = 1 := tendsto_nhds_unique_of_frequently_eq
        ((d1.continuousOn.continuousAt n).tendsto.mul t1) tendsto_const_nhds (fr.mono fun x hx => by
          have := d2 x hx.2
          rw [c2 x hx.2, smul_smul] at this
          exact smul_left_injective ℂ hx.1 (this.symm.trans (one_smul _ _).symm))
      have c0 := right_ne_zero_of_mul_eq_one e1
      have e2 : Real.exp (φ W q y) * ‖c y‖ = Real.exp (φ W' q' (y + l)) :=
        tendsto_nhds_unique_of_frequently_eq
          (((m.cont _ _ a).continuousAt ((h.hol _ _ a).1.mem_nhds hy.1)).tendsto.rexp.mul t1.norm)
          (ContinuousAt.comp (f := (· + l)) ((m.cont _ _ a').continuousAt
            ((h.hol _ _ a').1.mem_nhds hy.2)) (by fun_prop)).tendsto.rexp (fr.mono fun x hx => by
            have := m.rel _ _ _ _ a a' l hl x hx.2.1 hx.2.2
            rw [c2 x hx.2, norm_smul, ← mul_assoc] at this
            exact mul_right_cancel₀ (norm_ne_zero_iff.2 hx.1) this)
      have := congrArg Real.log e2
      rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 c0), Real.log_exp,
        Real.log_exp] at this
      exact ⟨c0, by linarith⟩
  have n := o.mem_nhds ⟨hz, hz'⟩
  have c0 := (k z ⟨hz, hz'⟩).1
  refine ⟨fun y => Complex.log (c y / c z) + Real.log ‖c z‖, ?_⟩
  filter_upwards [n, ((c1.continuousOn.continuousAt n).div_const (c z)).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp [c0]))]
    with y hy hs
  refine ⟨(((c1.differentiableAt (o.mem_nhds hy)).mul_const (c z)⁻¹).clog hs).add_const _, ?_⟩
  rw [(k y hy).2, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
    Real.log_div (norm_ne_zero_iff.2 (k y hy).1) (norm_ne_zero_iff.2 c0), sub_add_cancel]

theorem exists_periodic_pluriharmonic_correction {r D : ℝ} (hr : 0 < r) (hD : ∀ x, ∃ l ∈ Λ,
    ‖x - l‖ ≤ D)
    (Ψ : (Fin g → ℂ) → (Fin g → ℂ) → ℝ) (hc : ∀ x, Continuous (Ψ x))
    (rel : ∀ x x', ∀ l ∈ Λ, ∀ y ∈ ball x (10 * r), y + l ∈ ball x' (10 * r) →
      PluriharmonicAt (fun z => Ψ x' (z + l) - Ψ x z) y) :
    ∃ (u : (Fin g → ℂ) → ℝ) (H : Matrix (Fin g) (Fin g) ℂ), Continuous u ∧
      (∀ l ∈ Λ, ∀ x, u (x + l) = u x) ∧ H.IsHermitian ∧
      ∀ x, PluriharmonicAt (fun y => Ψ x y + u y + -(Real.pi / 2 * (hermitianForm H y y).re))
        x := by
  obtain ⟨ρ, h⟩ := exists_radial_kernel (g := g) hr
  obtain ⟨s1, s2⟩ := h.exists_periodic_solution hD
  have nb : ∀ (x : Fin g → ℂ) {a : ℝ}, 0 < a → ∀ᶠ y in 𝓝 x, y ∈ ball x (a * r) := fun x _ ha =>
    ball_mem_nhds x (mul_pos ha hr)
  let G := fun x => smoothing ρ (Ψ x) x - Ψ x x
  have g1 : ∀ x, ∀ l ∈ Λ, ∀ y ∈ ball x (8 * r), G (y + l) = smoothing ρ (Ψ x) y - Ψ x y :=
    fun x l hl y hy => by
      have e1 := h.average_eq_self (x := y) hr fun z hz => rel x (y + l) l hl z
        (ball_subset_ball' (by linarith [mem_ball.1 hy]) hz)
        (by rw [mem_ball, dist_add_right]; linarith [mem_ball.1 hz])
      have e2 := h.average_add (f := fun z => Ψ (y + l) (z + l) - Ψ x z) (by
        have := hc; fun_prop) (hc x) y
      have e3 : smoothing ρ (Ψ (y + l)) (y + l) = _ := (h.average_congr fun t _ => by
        rw [sub_add_cancel, sub_add_eq_add_sub]).trans e2
      simp only [G]
      linarith
  obtain ⟨u, m, u1, u2, u3⟩ := s1 G (continuous_iff_continuousAt.2 fun x =>
    ((h.contDiff_average (hc x)).continuous.sub (hc x)).continuousAt.congr ((nb x (a := 8) (by
      norm_num)).mono
      fun y hy => by simpa using (g1 x 0 Λ.zero_mem y hy).symm))
    fun l hl x => g1 x l hl x (mem_ball_self (by positivity))
  let P := fun x y => Ψ x y + u y
  have pc : ∀ x, Continuous (P x) := fun x => (hc x).add u1
  have p1 : ∀ x, ∀ y ∈ ball x (8 * r), smoothing ρ (P x) y = P x y + m := fun x y hy => by
    have := g1 x 0 Λ.zero_mem y hy
    rw [add_zero] at this
    rw [h.average_add (hc x) u1, u3, this]
    ring
  have p2 : ∀ x, ∀ y ∈ ball x (8 * r), ContDiffAt ℝ (⊤ : ℕ∞) (P x) y := fun x y hy =>
    ((h.contDiff_average (pc x)).sub (contDiff_const (c := m))).contDiffAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz =>
        eq_sub_of_add_eq (p1 x z hz).symm)
  have l1 : ∀ v w x, ∀ l ∈ Λ, ∀ y ∈ ball x (8 * r),
      leviForm (P (y + l)) (y + l) v w = leviForm (P x) y v w := fun v w x l hl y hy => by
    have a := rel x (y + l) l hl y (ball_subset_ball (by linarith) hy) (mem_ball_self (by
      positivity))
    rw [leviForm_congr_translate (f' :=
      fun z => P x z + (Ψ (y + l) (z + l) - Ψ x z)) (.of_forall fun z => by
      simp only [P,
        u2 l hl]; ring), leviForm_add (p2 x y hy) a.contDiffAt, a.leviForm_eq_zero, add_zero]
  have l2 : ∀ v w x, leviForm (P x) x v w = leviForm (P 0) 0 v w := fun v w => by
    choose Q q1 q2 q3 using fun x => exists_contDiff_hasCompactSupport_eqOn_ball le_rfl (by
      positivity : 0 < 4 * r) (by linarith) (p2 x)
    have q4 : ∀ x, ∀ y ∈ ball x (4 * r), leviForm (P y) y v w = leviForm (Q x) y v w :=
      fun x y hy => by
      have a := l1 v w x 0 Λ.zero_mem y (ball_subset_ball (by linarith) hy)
      have b := leviForm_congr_translate (f := P x) (f' := Q x) (x := y) (l := 0)
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => by
          simpa using (q3 x z hz).symm) v w
      rw [add_zero] at a b
      exact a.trans b
    refine s2 (fun x => leviForm (P x) x v w) (continuous_iff_continuousAt.2 fun x =>
      (continuous_leviForm (q1 x) v w).continuousAt.congr ((nb x (by norm_num)).mono
        fun y hy => (q4 x y hy).symm)) (fun l hl x => l1 v w x l hl x (mem_ball_self (by
          positivity)))
      fun x => ?_
    have a : PluriharmonicAt (fun _ => m) x :=
      ⟨fun _ => m, .of_forall fun _ => ⟨differentiableAt_const _, rfl⟩⟩
    have b := leviForm_congr_translate (f := smoothing ρ (Q x)) (f' :=
      fun z => P x z + m) (x := x) (l := 0)
      ((nb x one_pos).mono fun z hz => by
        rw [add_zero, ← p1 x z (ball_subset_ball (by linarith) hz)]
        refine h.average_congr fun t ht => q3 x _ ?_
        have := dist_triangle (z - t) z x
        rw [dist_eq_norm (z - t) z, sub_sub_cancel_left, norm_neg] at this
        rw [mem_ball] at hz ⊢
        linarith) v w
    rw [add_zero, h.leviForm_average (q1 x) (q2 x), leviForm_add (p2 x x (mem_ball_self (by
      positivity))) a.contDiffAt,
      a.leviForm_eq_zero, add_zero] at b
    rw [← b]
    refine h.average_congr fun t ht => q4 x _ ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith
  have p0 := p2 0 0 (mem_ball_self (by positivity))
  let J : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := Complex.I • ContinuousLinearMap.id ℝ _
  let B := fderiv ℝ (fderiv ℝ (P 0)) 0
  obtain ⟨H, h1, h2, h3⟩ := exists_hermitian_leviForm_eq (B + B.bilinearComp J J)
    (fun v w => by simp [B, J, fderiv_fderiv_comm p0 v, fderiv_fderiv_comm p0 (Complex.I • v)])
    fun v w => by simp [J, smul_smul, add_comm]
  refine ⟨u, H, u1, u2, h1, fun x => pluriharmonic_of_leviForm_eq_zero (by positivity : 0 < 8 * r)
    (fun y hy => (p2 x y hy).add h2.contDiffAt) fun y hy v w => ?_⟩
  have a := l1 v w x 0 Λ.zero_mem y hy
  rw [add_zero, l2] at a
  rw [leviForm_add (p2 x y hy) h2.contDiffAt, ← a, h3, leviForm,
    secondDerivative_eq_fderiv_fderiv p0, secondDerivative_eq_fderiv_fderiv p0]
  simp [B, J]

end

open Metric in
theorem IsCartierData.exists_flat_metric (h : IsCartierData Λ R) (k : IsFullLattice Λ) :
    ∃ (φ : _) (H : Matrix (Fin g) (Fin g) ℂ),
    IsBundleMetric Λ R φ ∧ H.IsHermitian ∧ ∀ W q, R W q → ∀ x ∈ W, ∃ f : (Fin g → ℂ) → ℂ,
      ∀ᶠ z in 𝓝 x,
      DifferentiableAt ℂ f z ∧ φ W q z = Real.pi / 2 * (hermitianForm H z z).re + (f z).re := by
  obtain ⟨φ, m⟩ := h.exists_metric k
  obtain ⟨D, hD⟩ := exists_norm_sub_lattice_le k
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ x, ∃ W q, R W q ∧ ball x δ ⊆ W := by
    choose W q a b using h.ex
    obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall 0 D)
      (fun x => (h.hol _ _ (b x)).1) fun x _ => Set.mem_iUnion.2 ⟨x, a x⟩
    refine ⟨δ, δ0, fun x => ?_⟩
    obtain ⟨l, l1, l2⟩ := hD x
    obtain ⟨i, hi⟩ := hδ _ (mem_closedBall_zero_iff.2 l2)
    exact ⟨_, _, h.per _ (neg_mem l1) _ _ (b i), fun y hy => hi (by
      rwa [mem_ball, sub_eq_add_neg, dist_add_right])⟩
  choose W q a b using hδ
  have lt : 10 * (δ / 20) < δ := by linarith
  choose Ψ p1 _ p3 using fun x => exists_continuous_hasCompactSupport_eqOn_ball (by
    positivity) lt ((m.cont _ _ (a x)).mono (b x))
  have b' := fun x => (ball_subset_ball lt.le).trans (b x)
  obtain ⟨u, H, u1, u2, h1, h2⟩ := exists_periodic_pluriharmonic_correction (r := δ / 20) (by
    positivity) hD Ψ p1 fun x x' l hl y hy hy' => by
    refine (pluriharmonic_metric_sub h m (a x) (a x') hl (b' x hy) (b' x' hy')).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hy, (continuous_add_const l).continuousAt.eventually
      (isOpen_ball.mem_nhds hy')] with z c d
    rw [p3 _ _ c, p3 _ _ d]
  refine ⟨fun W q z => φ W q z + u z, H, ⟨fun W q c => (m.cont W q c).add u1.continuousOn,
    fun W q W' q' c c' l hl z hz hz' => ?_⟩, h1, fun W' q' c x hx => ?_⟩
  · rw [u2 l hl, Real.exp_add, Real.exp_add, mul_right_comm, m.rel _ _ _ _ c c' l hl z hz hz',
      mul_right_comm]
  · obtain ⟨f, hf⟩ :=
      (h2 x).add (pluriharmonic_metric_sub h m (a x) c Λ.zero_mem (b x (mem_ball_self δ0))
      (by rwa [add_zero]))
    refine ⟨f, ?_⟩
    filter_upwards [hf, ball_mem_nhds x (by positivity : 0 < 10 * (δ / 20))] with z c d
    refine ⟨c.1, ?_⟩
    rw [← c.2, p3 _ _ d, add_zero]
    ring

end Abc.ComplexTorus

end
