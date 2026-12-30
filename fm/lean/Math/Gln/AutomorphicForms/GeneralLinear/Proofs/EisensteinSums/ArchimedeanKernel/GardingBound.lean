import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.GardingDensity

open Filter Set MeasureTheory
open scoped Classical Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GardingVectorBound
open GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {π : Aˣ →* (V →L[ℂ] V)}

theorem garding_smooth_vector_mem_closed_convex [CompleteSpace V] {v : V} (h : v ∈ ContinuousVectors π) {ε : ℝ} (e0 : 0 < ε) :
    ∃ w, IsSmoothVector₂ π w ∧ ∀ S : Set V, IsClosed S → Convex ℝ S → (∀ g : Aˣ, ‖(g : A) - 1‖ ≤ ε → π g v ∈ S) → w ∈ S := by
  borelize A
  have := FiniteDimensional.complete ℝ A
  have := FiniteDimensional.proper ℝ A
  let μ : Measure A := .addHaar
  have ca : ∀ g : Aˣ, ContinuousAt (orb π v) g := cAt (Continuous.congr h fun g => (orb_unit π _ g).symm)
  obtain ⟨δ, d0, hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((nh (1 : Aˣ)).and
    (Metric.closedBall_mem_nhds (1 : A) e0))
  simp only [Units.val_one] at hd
  let α := (⟨δ / 4, δ / 2, by positivity, by linarith⟩ : ContDiffBump (1 : A)).normed μ
  have a0 : ∀ m, α m ≠ 0 → ‖m - 1‖ < δ / 2 := fun m hm =>
    mem_ball_iff_norm.1 ((ContDiffBump.support_normed_eq _).le hm)
  have a1 : ∫ m, α m ∂μ = 1 := ContDiffBump.integral_normed _
  let f := (Metric.closedBall (1 : A) δ).indicator (orb π v)
  have fi : Integrable f μ := (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun m hm => by
    obtain ⟨g, rfl⟩ := (hd hm).1
    exact (ca g).continuousWithinAt).integrable_indicator measurableSet_closedBall
  let s := {g : A | IsUnit g} ∩ {g | ‖g - 1‖ * (‖(1 : A)‖ + δ / 2) < δ / 2}
  have so : IsOpen s := Units.isOpen.inter (isOpen_lt (by fun_prop) continuous_const)
  have s1 : (1 : A) ∈ s := ⟨isUnit_one, by simpa using d0⟩
  have sp : ∀ g ∈ s, ∀ m, α m ≠ 0 → g * m ∈ Metric.closedBall (1 : A) δ := fun g hg m hm => by
    have a := a0 m hm
    have b : ‖g - 1‖ * _ < _ := hg.2
    have c : ‖m‖ ≤ ‖(1 : A)‖ + δ / 2 := by linarith [norm_le_norm_add_norm_sub' m 1]
    rw [mem_closedBall_iff_norm, show g * m - 1 = (g - 1) * m + (m - 1) by noncomm_ring]
    nlinarith [norm_add_le ((g - 1) * m) (m - 1), norm_mul_le (g - 1) m, norm_nonneg (g - 1)]
  have par : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (F : A → W) (r : ℕ), LocallyIntegrable F μ →
      ContDiffAt ℝ r (fun g => ∫ m, α (Ring.inverse g * m) • F m ∂μ) 1 := fun W _ _ F r hF => by
    have := contDiffOn_convolution_right_with_param_comp (n := r) (ContinuousLinearMap.lsmul ℝ ℝ).flip (v := fun _ => (0 : A))
      contDiffOn_const (g := fun g x => α (Ring.inverse g * -x)) so (isCompact_closedBall (1 : A) δ).neg (fun g x hg hx =>
        by_contra fun n => hx (Set.mem_neg.2 (by simpa only [Ring.mul_inverse_cancel_left _ _ hg.1] using sp g hg _ n))) hF
      fun ⟨g, x⟩ ⟨⟨⟨u, e⟩, _⟩, _⟩ => ((ContDiffBump.contDiff_normed _).contDiffAt.comp _ ((ContDiffAt.comp (g, x)
        (e ▸ contDiffAt_ringInverse ℝ u) contDiffAt_fst).mul contDiffAt_snd.neg)).contDiffWithinAt
    simpa [convolution] using this.contDiffAt (so.mem_nhds s1)
  have ch : ∀ g : Aˣ, ∃ J : ℝ, ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (F : A → W),
      ∫ m, α m • F (g * m) ∂μ = J • ∫ m, α (Ring.inverse (g : A) * m) • F m ∂μ := fun g => by
    let L := (Units.mulLeftLinearEquiv ℝ A g).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have e := Measure.map_linearMap_addHaar_eq_smul_addHaar μ (Units.mulLeftLinearEquiv ℝ A g).isUnit_det'.ne_zero
    generalize ENNReal.ofReal _ = J at e
    refine ⟨J.toReal, fun W _ _ F => ?_⟩
    rw [← integral_smul_measure, ← e]
    exact Eq.trans (by simp [L]) (integral_map_equiv L _).symm
  have af : Integrable (fun m => α m • f m) μ :=
    fi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport (ContDiffBump.continuous_normed _)
      (ContDiffBump.hasCompactSupport_normed _)
  have fe : ∀ g ∈ s, ∀ m, α m • f (g * m) = α m • orb π v (g * m) := fun g hg m => by
    by_cases c : α m = 0
    · rw [c, zero_smul, zero_smul]
    · exact congrArg _ (indicator_of_mem (sp g hg m c) _)
  refine ⟨∫ m, α m • f m ∂μ, fun r => (((par ℝ (fun _ => 1) r (locallyIntegrable_const 1)).inv (by simp [a1])).smul
    (par V f r fi.locallyIntegrable)).congr_of_eventuallyEq (mem_of_superset (so.mem_nhds s1) ?_), fun S c cv i => ?_⟩
  · rintro _ ⟨⟨g, rfl⟩, hg⟩
    obtain ⟨J, hJ⟩ := ch g
    have j := hJ ℝ fun _ => 1
    simp only [smul_eq_mul, mul_one, a1] at j
    simp only [mem_setOf_eq, smul_eq_mul, mul_one, Pi.smul_apply', Pi.inv_apply]
    rw [orb_unit, ← eq_inv_of_mul_eq_one_left j.symm, ← hJ, ← (π g).integral_comp_comm af]
    refine congrArg _ (funext fun m => ?_)
    have := fe 1 s1 m
    rw [one_mul] at this
    rw [this, fe g ⟨g.isUnit, hg⟩, ContinuousLinearMap.map_smul_of_tower]
    simpa using congrArg (α m • ·) (orb_mul π v g 1 m).symm
  · have am : Measurable fun m => Real.toNNReal (α m) := (ContDiffBump.continuous_normed _).measurable.real_toNNReal
    have ae : ∀ m (x : V), Real.toNNReal (α m) • x = α m • x := fun m x => by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (ContDiffBump.nonneg_normed _ _)]
    let ν : Measure A := μ.withDensity fun m => (Real.toNNReal (α m) : ENNReal)
    have ai : Integrable α μ := ContDiffBump.integrable_normed _
    have : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have := ofReal_integral_eq_lintegral_ofReal ai (.of_forall fun m => ContDiffBump.nonneg_normed _ _)
      rw [a1, ENNReal.ofReal_one] at this
      exact this.symm⟩
    have e : ∫ m, α m • f m ∂μ = ∫ m, f m ∂ν := by
      rw [integral_withDensity_eq_integral_smul am]
      exact congrArg _ (funext fun m => (ae m _).symm)
    rw [e]
    refine cv.integral_mem c ?_ ((integrable_withDensity_iff_integrable_smul am).2 (af.congr (.of_forall fun m => (ae m _).symm)))
    refine (ae_withDensity_iff am.coe_nnreal_ennreal).2 (.of_forall fun m hm => ?_)
    have c0 : α m ≠ 0 := fun z => hm (by simp only [α] at z; simp [α, z])
    have b := one_mul m ▸ sp 1 s1 m c0
    obtain ⟨u, rfl⟩ := (hd b).1
    rw [show f u = _ from indicator_of_mem b _, orb_unit]
    exact i u (mem_closedBall_iff_norm.1 (hd b).2)

theorem main : GeneralLinearForms.EisensteinSums.GardingSmoothVectorDensity := by
  intro k _ _ n B _ _ _ ρ v δ hc hδ
  exact garding_smooth_vector_mem_closed_convex (π := ρ) (v := v) hc hδ

end GeneralLinearForms.Proofs₂.GardingVectorBound
