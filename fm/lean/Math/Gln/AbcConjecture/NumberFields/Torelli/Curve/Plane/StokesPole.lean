import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.StokesDisc

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem dzBar_eq_zero_of_notMem_tsupport {u : ℂ} (hu : u ∉ tsupport f) : dzBar f u = 0 := by
  rw [dzBar_congr (notMem_tsupport_iff_eventuallyEq.1 hu), show (0 : ℂ → ℂ) = fun _ => (0 : ℂ) from rfl, dzBar_const]

theorem integral_dzBar_pole (h : ∀ u ≠ c, ContDiffAt ℝ 1 f u) (hc : HasCompactSupport f) (hi : Integrable (dzBar f))
    (hr : HasResC f c r) : ∫ u, dzBar f u = -π * r := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball c
  set b := max R 1 with hbd
  have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsupp : tsupport f ⊆ ball c b := hR.trans (ball_subset_ball (le_max_left _ _))
  have hout : ∀ u, u ∉ ball c b → dzBar f u = 0 := fun u hu => dzBar_eq_zero_of_notMem_tsupport fun h' => hu (hsupp h')
  have hall : ∫ u, dzBar f u = ∫ u in ball c b, dzBar f u :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => hout u hu).symm
  have hsph : ∀ z ∈ sphere c b, f z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      have := mem_ball.1 (hsupp h'); rw [mem_sphere] at hz; linarith
  have hb0 : (∮ z in C(c, b), f z) = 0 := by
    rw [circleIntegral.integral_congr hb.le (g := fun _ => (0 : ℂ)) hsph]; simp [circleIntegral]
  have key : ∀ n : ℕ, ∫ u, dzBar f u = -(π * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(c, b / ((n : ℝ) + 2)), f z)) +
      ∫ u in closedBall c (b / ((n : ℝ) + 2)), dzBar f u := by
    intro n
    set a := b / ((n : ℝ) + 2)
    have ha : 0 < a := by positivity
    have hab : a < b := Plane_rad_lt hb n
    have hann := integral_dzBar_annulus (f := f) (c := c) ha hab.le (fun u hu => h u fun h' => by
      rw [h'] at hu; exact hu.2 (mem_ball_self ha))
    rw [integral_diff measurableSet_closedBall hi.integrableOn (closedBall_subset_ball hab), hb0] at hann
    rw [hall]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (I : ℂ) ≠ 0 := I_ne_zero
    field_simp at hann ⊢
    linear_combination hann
  have hlim : Tendsto (fun n : ℕ => -(π * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(c, b / ((n : ℝ) + 2)), f z)) +
      ∫ u in closedBall c (b / ((n : ℝ) + 2)), dzBar f u) atTop (𝓝 (-(π * r) + 0)) :=
    ((hr.comp (Plane_rad_tendsto hb)).const_mul (π : ℂ)).neg.add (Plane_tendsto_small_ball hb hi.integrableOn)
  have := tendsto_nhds_unique (tendsto_const_nhds (x := ∫ u, dzBar f u)) (hlim.congr fun n => (key n).symm)
  rw [this]; ring

end AbcNumberFields.Torelli
