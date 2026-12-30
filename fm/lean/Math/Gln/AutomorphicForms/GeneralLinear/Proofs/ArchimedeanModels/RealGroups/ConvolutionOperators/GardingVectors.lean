import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.GardingDensity

open Filter Set MeasureTheory
open scoped Classical Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GardingVectorConvolution
open GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {π : Aˣ →* (V →L[ℂ] V)}

theorem par (μ : Measure A) [μ.IsAddHaarMeasure] (α : A → ℝ) (a1 : ContDiff ℝ ∞ α) (a2 : HasCompactSupport α)
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (F : A → W) (r : ℕ) (hF : LocallyIntegrable F μ) :
    ContDiffAt ℝ r (fun g => ∫ m, α (Ring.inverse g * m) • F m ∂μ) 1 := by
  have := FiniteDimensional.complete ℝ A
  have := FiniteDimensional.proper ℝ A
  let K' : Set A := (fun p : A × A => p.1 * p.2) '' (Metric.closedBall (1 : A) 1 ×ˢ tsupport α)
  have cK : IsCompact K' := ((isCompact_closedBall _ _).prod a2).image (continuous_fst.mul continuous_snd)
  let s := {g : A | IsUnit g} ∩ Metric.ball 1 1
  have so : IsOpen s := Units.isOpen.inter Metric.isOpen_ball
  have s1 : (1 : A) ∈ s := ⟨isUnit_one, Metric.mem_ball_self one_pos⟩
  have sp : ∀ g ∈ s, ∀ m, α m ≠ 0 → g * m ∈ K' := fun g hg m hm =>
    ⟨(g, m), ⟨Metric.ball_subset_closedBall hg.2, subset_tsupport _ hm⟩, rfl⟩
  have := contDiffOn_convolution_right_with_param_comp (n := r) (ContinuousLinearMap.lsmul ℝ ℝ).flip (v := fun _ => (0 : A))
    contDiffOn_const (g := fun g x => α (Ring.inverse g * -x)) so cK.neg (fun g x hg hx =>
      by_contra fun n => hx (Set.mem_neg.2 (by simpa only [Ring.mul_inverse_cancel_left _ _ hg.1] using sp g hg _ n))) hF
    fun ⟨g, x⟩ ⟨⟨⟨u, e⟩, _⟩, _⟩ => ((a1.of_le (by exact_mod_cast le_top)).contDiffAt.comp _ ((ContDiffAt.comp (g, x)
      (e ▸ contDiffAt_ringInverse ℝ u) contDiffAt_fst).mul contDiffAt_snd.neg)).contDiffWithinAt
  simpa [convolution] using this.contDiffAt (so.mem_nhds s1)

theorem ch (μ : Measure A) [μ.IsAddHaarMeasure] (g : Aˣ) : ∃ J : ℝ, ∀ (α : A → ℝ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (F : A → W),
    ∫ m, α m • F (g * m) ∂μ = J • ∫ m, α (Ring.inverse (g : A) * m) • F m ∂μ := by
  let L := (Units.mulLeftLinearEquiv ℝ A g).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have e := Measure.map_linearMap_addHaar_eq_smul_addHaar μ (Units.mulLeftLinearEquiv ℝ A g).isUnit_det'.ne_zero
  generalize ENNReal.ofReal _ = J at e
  refine ⟨J.toReal, fun α W _ _ F => ?_⟩
  rw [← integral_smul_measure, ← e]
  exact Eq.trans (by simp [L]) (integral_map_equiv L _).symm

theorem garding_integrable_and_smooth [CompleteSpace V] (μ : Measure A) [μ.IsAddHaarMeasure] {v : V} (h : v ∈ ContinuousVectors π) (α : A → ℝ) (a1 : ContDiff ℝ ∞ α)
    (a2 : HasCompactSupport α) (a3 : tsupport α ⊆ {m | IsUnit m}) :
    Integrable (fun m => α m • orb π v m) μ ∧ IsSmoothVector₂ π (∫ m, α m • orb π v m ∂μ) := by
  have := FiniteDimensional.complete ℝ A
  have := FiniteDimensional.proper ℝ A
  have ca : ∀ g : Aˣ, ContinuousAt (orb π v) g := cAt (Continuous.congr h fun g => (orb_unit π _ g).symm)
  obtain ⟨δ, d0, hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (nh (1 : Aˣ))
  simp only [Units.val_one] at hd
  let K' : Set A := (fun p : A × A => p.1 * p.2) '' (Metric.closedBall (1 : A) δ ×ˢ tsupport α)
  have cK : IsCompact K' := ((isCompact_closedBall _ _).prod a2).image (continuous_fst.mul continuous_snd)
  have uK : ∀ m ∈ K', IsUnit m := by
    rintro _ ⟨⟨g, m⟩, ⟨hg, hm⟩, rfl⟩
    exact (hd hg).mul (a3 hm)
  let f := K'.indicator (orb π v)
  have fi : Integrable f μ := (ContinuousOn.integrableOn_compact cK fun m hm => by
    obtain ⟨g, rfl⟩ := uK m hm
    exact (ca g).continuousWithinAt).integrable_indicator cK.isClosed.measurableSet
  let s := {g : A | IsUnit g} ∩ Metric.ball 1 δ
  have so : IsOpen s := Units.isOpen.inter Metric.isOpen_ball
  have s1 : (1 : A) ∈ s := ⟨isUnit_one, Metric.mem_ball_self d0⟩
  have sp : ∀ g ∈ s, ∀ m, α m ≠ 0 → g * m ∈ K' := fun g hg m hm =>
    ⟨(g, m), ⟨Metric.ball_subset_closedBall hg.2, subset_tsupport _ hm⟩, rfl⟩
  let α₀ := (⟨1, 2, by positivity, by linarith⟩ : ContDiffBump (1 : A)).normed μ
  have b1 : ∫ m, α₀ m ∂μ = 1 := ContDiffBump.integral_normed _
  have af : Integrable (fun m => α m • f m) μ :=
    fi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport a1.continuous a2
  have fe : ∀ g ∈ s, ∀ m, α m • f (g * m) = α m • orb π v (g * m) := fun g hg m => by
    by_cases c : α m = 0
    · rw [c, zero_smul, zero_smul]
    · exact congrArg _ (indicator_of_mem (sp g hg m c) _)
  have e0 : (fun m => α m • orb π v m) = fun m => α m • f m := funext fun m => by
    have := fe 1 s1 m
    rw [one_mul] at this
    exact this.symm
  rw [e0]
  refine ⟨af, fun r => (((par μ α₀ (ContDiffBump.contDiff_normed _) (ContDiffBump.hasCompactSupport_normed _) ℝ (fun _ => 1) r
    (locallyIntegrable_const 1)).inv (by simp [b1])).smul
    (par μ α a1 a2 V f r fi.locallyIntegrable)).congr_of_eventuallyEq (mem_of_superset (so.mem_nhds s1) ?_)⟩
  rintro _ ⟨⟨g, rfl⟩, hg⟩
  obtain ⟨J, hJ⟩ := ch μ g
  have j := hJ α₀ ℝ fun _ => 1
  simp only [smul_eq_mul, mul_one, b1] at j
  simp only [mem_setOf_eq, smul_eq_mul, mul_one, Pi.smul_apply', Pi.inv_apply]
  rw [orb_unit, ← eq_inv_of_mul_eq_one_left j.symm, ← hJ, ← (π g).integral_comp_comm af]
  refine congrArg _ (funext fun m => ?_)
  have := fe 1 s1 m
  rw [one_mul] at this
  rw [this, fe g ⟨g.isUnit, hg⟩, ContinuousLinearMap.map_smul_of_tower]
  simpa using congrArg (α m • ·) (orb_mul π v g 1 m).symm

end GeneralLinearForms.Proofs₂.GardingVectorConvolution
