import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.StokesAnnulus

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_rad_tendsto {b : ℝ} (hb : 0 < b) : Tendsto (fun n : ℕ => b / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mem_Ioi.2 (by positivity)⟩
  have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  simpa using this.const_div_atTop b |>.congr fun n => rfl

theorem Plane_rad_lt {b : ℝ} (hb : 0 < b) (n : ℕ) : b / ((n : ℝ) + 2) < b := by
  rw [div_lt_iff₀ (by positivity)]; nlinarith [n.cast_nonneg (α := ℝ)]

theorem Plane_tendsto_small_ball {g : ℂ → ℂ} {b : ℝ} (hb : 0 < b) (hi : IntegrableOn g (closedBall c b)) :
    Tendsto (fun n : ℕ => ∫ u in closedBall c (b / ((n : ℝ) + 2)), g u) atTop (𝓝 0) := by
  have hanti : Antitone fun n : ℕ => closedBall c (b / ((n : ℝ) + 2)) := fun m n hmn =>
    closedBall_subset_closedBall (div_le_div_of_nonneg_left hb.le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2)))
  have := tendsto_setIntegral_of_antitone (μ := volume) (f := g) (fun n => measurableSet_closedBall) hanti
    ⟨0, hi.mono_set (closedBall_subset_closedBall (by
      have := Plane_rad_lt hb 0; linarith))⟩
  have hnull : volume (⋂ n : ℕ, closedBall c (b / ((n : ℝ) + 2))) = 0 := by
    refine measure_mono_null (fun u hu => ?_) (measure_singleton c)
    rw [mem_iInter] at hu
    have hd : ∀ n : ℕ, dist u c ≤ b / ((n : ℝ) + 2) := fun n => mem_closedBall.1 (hu n)
    have h0 : dist u c ≤ 0 := ge_of_tendsto' ((Plane_rad_tendsto hb).mono_right nhdsWithin_le_nhds) hd
    exact mem_singleton_iff.2 (dist_le_zero.1 h0)
  rwa [setIntegral_measure_zero _ hnull] at this

theorem integral_dzBar_ball {b : ℝ} (hb : 0 < b) (h : ∀ u ∈ closedBall c b, ContDiffAt ℝ 1 f u) :
    ∫ u in ball c b, dzBar f u = (2 * I : ℂ)⁻¹ * ∮ z in C(c, b), f z := by
  have hdc : ContinuousOn (dzBar f) (closedBall c b) := fun u hu =>
    (contDiffAt_dzBar (n := 0) (by simpa using h u hu)).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (closedBall c b) := fun u hu => (h u hu).continuousAt.continuousWithinAt
  have hI : IntegrableOn (dzBar f) (closedBall c b) := hdc.integrableOn_compact (isCompact_closedBall c b)
  obtain ⟨M, hM⟩ := (isCompact_closedBall c b).exists_bound_of_continuousOn hfc
  set D := (∫ u in ball c b, dzBar f u) - (2 * I : ℂ)⁻¹ * ∮ z in C(c, b), f z
  have key : ∀ n : ℕ, D = (∫ u in closedBall c (b / ((n : ℝ) + 2)), dzBar f u) -
      (2 * I : ℂ)⁻¹ * ∮ z in C(c, b / ((n : ℝ) + 2)), f z := by
    intro n
    set a := b / ((n : ℝ) + 2)
    have ha : 0 < a := by positivity
    have hab : a < b := Plane_rad_lt hb n
    have hann := integral_dzBar_annulus (f := f) (c := c) ha hab.le (fun u hu => h u hu.1)
    have hsub : closedBall c a ⊆ ball c b := closedBall_subset_ball hab
    rw [integral_diff measurableSet_closedBall (hI.mono_set ball_subset_closedBall) hsub] at hann
    simp only [D]
    linear_combination hann
  have hlim : Tendsto (fun n : ℕ => (∫ u in closedBall c (b / ((n : ℝ) + 2)), dzBar f u) -
      (2 * I : ℂ)⁻¹ * ∮ z in C(c, b / ((n : ℝ) + 2)), f z) atTop (𝓝 (0 - (2 * I : ℂ)⁻¹ * 0)) := by
    refine (Plane_tendsto_small_ball hb hI).sub (Tendsto.const_mul _ ?_)
    refine squeeze_zero_norm (a := fun n : ℕ => 2 * π * (b / ((n : ℝ) + 2)) * M) (fun n => ?_) ?_
    · refine circleIntegral.norm_integral_le_of_norm_le_const (by positivity) fun z hz => hM z ?_
      exact sphere_subset_closedBall.trans (closedBall_subset_closedBall (Plane_rad_lt hb n).le) hz
    · have := ((Plane_rad_tendsto hb).mono_right nhdsWithin_le_nhds).const_mul (2 * π) |>.mul_const M
      simpa using this
  have hD : D = 0 := by
    have := tendsto_nhds_unique (tendsto_const_nhds (x := D)) (hlim.congr fun n => (key n).symm)
    simpa using this
  simp only [D] at hD
  exact sub_eq_zero.1 hD

end AbcNumberFields.Torelli
