import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.RadialCutoff

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_deriv_fst (Φ : ℝ × ℝ → ℂ) {t θ : ℝ} (hΦ : DifferentiableAt ℝ Φ (t, θ)) :
    fderiv ℝ Φ (t, θ) (1, 0) = deriv (fun s => Φ (s, θ)) t := by
  have := hΦ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
  exact this.deriv.symm

theorem Plane_deriv_snd (Φ : ℝ × ℝ → ℂ) {t θ : ℝ} (hΦ : DifferentiableAt ℝ Φ (t, θ)) :
    fderiv ℝ Φ (t, θ) (0, 1) = deriv (fun s => Φ (t, s)) θ := by
  have := hΦ.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  exact this.deriv.symm

theorem Plane_exp_conj (θ : ℝ) : exp (θ * I) * conj (exp (θ * I)) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp

theorem Plane_circleMap_zero (t θ : ℝ) : circleMap 0 t θ = t * exp (θ * I) := by simp [circleMap]

theorem Plane_hasDerivAt_circleMap_radius (t θ : ℝ) :
    HasDerivAt (fun s : ℝ => circleMap c s θ) (exp (θ * I)) t := by
  have := (((hasDerivAt_id t).ofReal_comp).mul_const (exp (θ * I))).const_add c
  simpa [circleMap] using this

theorem Plane_hasDerivAt_exp (θ : ℝ) : HasDerivAt (fun s : ℝ => exp (s * I)) (exp (θ * I) * I) θ := by
  have := (((hasDerivAt_id θ).ofReal_comp).mul_const I).cexp
  simpa using this

theorem integral_dzBar_annulus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ u ∈ closedBall c b \ ball c a, ContDiffAt ℝ 1 f u) : ∫ u in ball c b \ closedBall c a, dzBar f u =
      (2 * I : ℂ)⁻¹ * ((∮ z in C(c, b), f z) - ∮ z in C(c, a), f z) := by
  set A := closedBall c b \ ball c a with hAd
  have hfd : ∀ u ∈ A, DifferentiableAt ℝ f u := fun u hu => (h u hu).differentiableAt one_ne_zero
  have hdc : ∀ u ∈ A, ContinuousAt (dzBar f) u := fun u hu =>
    (contDiffAt_dzBar (n := 0) (by simpa using h u hu)).continuousAt
  have hγA : ∀ t ∈ Icc a b, ∀ θ, circleMap c t θ ∈ A := fun t ht θ => by
    have ht0 : 0 ≤ t := ha.le.trans ht.1
    refine ⟨mem_closedBall.2 ?_, fun h' => ?_⟩
    · rw [dist_eq_norm, Plane_norm_circleMap ht0]; exact ht.2
    · have h2 := mem_ball.1 h'; rw [dist_eq_norm, Plane_norm_circleMap ht0] at h2; linarith [ht.1]
  have hL : ∫ u in ball c b \ closedBall c a, dzBar f u =
      ∫ t in a..b, ∫ θ in (-π)..π, (t : ℂ) * dzBar f (circleMap c t θ) := by
    have hsub : ball c b \ closedBall c a ⊆ A := diff_subset_diff ball_subset_closedBall (ball_subset_closedBall)
    have hnull : volume (sphere c a ∪ sphere c b) = 0 := by
      rw [measure_union_null_iff]; exact ⟨Measure.addHaar_sphere _ _ _, Measure.addHaar_sphere _ _ _⟩
    rw [← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (measurableSet_closedBall.diff measurableSet_ball).nullMeasurableSet hsub]
    · rw [← integral_indicator (measurableSet_closedBall.diff measurableSet_ball)]
      rw [Plane_polar_ann ha _ (fun u hu => indicator_of_notMem hu _)
        ((continuousOn_of_forall_continuousAt fun u hu => (hdc u hu)).congr fun u hu => indicator_of_mem hu _)]
      refine intervalIntegral.integral_congr fun t ht => intervalIntegral.integral_congr fun θ _ => ?_
      rw [uIcc_of_le hab] at ht
      rw [indicator_of_mem (hγA t ht θ)]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with u hu hu'
      exfalso
      apply hu
      have h1 := mem_closedBall.1 hu'.1.1
      have h2 : ¬ dist u c < a := hu'.1.2
      have h3 : ¬ (dist u c < b ∧ ¬ dist u c ≤ a) := fun h' => hu'.2 ⟨mem_ball.2 h'.1, fun h'' => h'.2 (mem_closedBall.1 h'')⟩
      by_cases h4 : dist u c = a
      · exact Or.inl (mem_sphere.2 h4)
      · right; apply mem_sphere.2; by_contra h5
        exact h3 ⟨lt_of_le_of_ne h1 h5, fun h6 => h4 (le_antisymm h6 (not_lt.1 h2))⟩
  set Q2 : ℝ × ℝ → ℂ := fun p => circleMap 0 p.1 p.2 * I * f (circleMap c p.1 p.2) with hQ2
  set G2 : ℝ × ℝ → ℂ := fun p => -(exp (p.2 * I) * f (circleMap c p.1 p.2)) with hG2
  have hγd : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => circleMap c q.1 q.2) p := by
    intro p; simp only [circleMap]; fun_prop
  have hγ0d : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => circleMap 0 q.1 q.2) p := by
    intro p; simp only [circleMap]; fun_prop
  have hed : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => exp (q.2 * I)) p := by
    intro p; fun_prop
  have hQd : ∀ p : ℝ × ℝ, p.1 ∈ Icc a b → DifferentiableAt ℝ Q2 p := fun p hp => by
    have := ((hγ0d p).mul_const I).mul ((hfd _ (hγA p.1 hp p.2)).comp p (hγd p))
    exact this
  have hGd : ∀ p : ℝ × ℝ, p.1 ∈ Icc a b → DifferentiableAt ℝ G2 p := fun p hp => by
    have := ((hed p).mul ((hfd _ (hγA p.1 hp p.2)).comp p (hγd p))).neg
    exact this
  have hdiv : ∀ t ∈ Icc a b, ∀ θ : ℝ,
      fderiv ℝ Q2 (t, θ) (1, 0) + fderiv ℝ G2 (t, θ) (0, 1) = 2 * I * t * dzBar f (circleMap c t θ) := by
    intro t ht θ
    rw [Plane_deriv_fst Q2 (hQd (t, θ) ht), Plane_deriv_snd G2 (hGd (t, θ) ht)]
    have hF := (hfd _ (hγA t ht θ)).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => circleMap 0 s θ) (exp (θ * I)) t := Plane_hasDerivAt_circleMap_radius t θ
    have h3 : HasDerivAt (fun s : ℝ => f (circleMap c s θ)) (fderiv ℝ f (circleMap c t θ) (exp (θ * I))) t :=
      hF.comp_hasDerivAt t (Plane_hasDerivAt_circleMap_radius t θ)
    have hQt := (h1.mul_const I).fun_mul h3
    have h4 : HasDerivAt (fun s : ℝ => f (circleMap c t s)) (fderiv ℝ f (circleMap c t θ) (circleMap 0 t θ * I)) θ :=
      hF.comp_hasDerivAt θ (hasDerivAt_circleMap c t θ)
    have hGθ := ((Plane_hasDerivAt_exp θ).fun_mul h4).fun_neg
    rw [show (fun s => Q2 (s, θ)) = fun s => circleMap 0 s θ * I * f (circleMap c s θ) from rfl, hQt.deriv,
      show (fun s => G2 (t, s)) = fun s : ℝ => -(exp (↑s * I) * f (circleMap c t s)) from rfl, hGθ.deriv,
      fderiv_eq_dz_add_dzBar, fderiv_eq_dz_add_dzBar]
    have he := Plane_exp_conj θ
    rw [Plane_circleMap_zero]
    simp only [map_mul, conj_ofReal, conj_I]
    linear_combination (2 * I * t * dzBar f (circleMap c t θ)) * he
  have hcQ : ContinuousOn Q2 (Icc a b ×ˢ Icc (-π) π) := fun p hp => (hQd p hp.1).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G2 (Icc a b ×ˢ Icc (-π) π) := fun p hp => (hGd p hp.1).continuousAt.continuousWithinAt
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hIi : IntegrableOn (fun x : ℝ × ℝ => fderiv ℝ Q2 x (1, 0) + fderiv ℝ G2 x (0, 1)) (Icc a b ×ˢ Icc (-π) π) := by
    have hc : ContinuousOn (fun x : ℝ × ℝ => 2 * I * x.1 * dzBar f (circleMap c x.1 x.2)) (Icc a b ×ˢ Icc (-π) π) := by
      refine ContinuousOn.mul (by fun_prop) ?_
      exact fun p hp => (ContinuousAt.comp (f := fun q : ℝ × ℝ => circleMap c q.1 q.2) (x := p)
        (hdc _ (hγA p.1 hp.1 p.2)) (hγd p).continuousAt).continuousWithinAt
    refine (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).congr_fun (fun p hp => ?_)
      (measurableSet_Icc.prod measurableSet_Icc)
    exact (hdiv p.1 hp.1 p.2).symm
  have hdt := integral2_divergence_prod_of_hasFDerivAt_off_countable Q2 G2 (fun p => fderiv ℝ Q2 p)
    (fun p => fderiv ℝ G2 p) a (-π) b π ∅ countable_empty
    (by rw [uIcc_of_le hab, uIcc_of_le hpi]; exact hcQ) (by rw [uIcc_of_le hab, uIcc_of_le hpi]; exact hcG)
    (fun p hp => (hQd p (by rw [min_eq_left hab, max_eq_right hab] at hp; exact Ioo_subset_Icc_self hp.1.1)).hasFDerivAt)
    (fun p hp => (hGd p (by rw [min_eq_left hab, max_eq_right hab] at hp; exact Ioo_subset_Icc_self hp.1.1)).hasFDerivAt)
    (by rw [uIcc_of_le hab, uIcc_of_le hpi]; exact hIi)
  have hper : ∀ t : ℝ, G2 (t, π) = G2 (t, -π) := fun t => by
    simp only [G2]
    have e1 : circleMap c t π = circleMap c t (-π) := by
      have := periodic_circleMap c t (-π)
      rw [show -π + 2 * π = π by ring] at this
      exact this
    have e2 : exp (π * I) = exp ((-π : ℝ) * I) := by
      rw [show ((π : ℝ) : ℂ) * I = ((-π : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]
    rw [e1, e2]
  have hlhs : (∫ t in a..b, ∫ θ in (-π)..π, (fun p => fderiv ℝ Q2 p) (t, θ) (1, 0) + (fun p => fderiv ℝ G2 p) (t, θ) (0, 1)) =
      ∫ t in a..b, ∫ θ in (-π)..π, 2 * I * ((t : ℂ) * dzBar f (circleMap c t θ)) := by
    refine intervalIntegral.integral_congr fun t ht => intervalIntegral.integral_congr fun θ _ => ?_
    rw [uIcc_of_le hab] at ht
    simp only
    rw [hdiv t ht θ]; ring
  rw [hlhs] at hdt
  simp only [hper, sub_self, zero_add] at hdt
  rw [hL]
  simp only [intervalIntegral.integral_const_mul] at hdt ⊢
  have e3 : ∀ s : ℝ, (∫ θ in (-π)..π, Q2 (s, θ)) = ∮ z in C(c, s), f z := fun s => (Plane_circle_sym s f).symm
  rw [e3, e3] at hdt
  rw [← hdt]
  have : (2 * I : ℂ) ≠ 0 := by simp [I_ne_zero]
  field_simp

end AbcNumberFields.Torelli
