import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.WalkExponential

open Complex Matrix MeasureTheory
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ} {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

noncomputable def regularisedLogCubeIntegral (Φ : Mat ℂ (g + g) → ℂ) (b : Fin d → Mat ℝ (g + g)) (η δ : ℝ)
    (k : Mat ℝ (g + g)) : ℝ :=
  ∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, Real.log (‖Φ (cx (k * eb b y))‖ ^ 2 + η)

theorem continuous_log_normSq_basisExp {W : Submodule ℝ (Ten ℝ J (g + g))} {b : Fin d → Mat ℝ (g + g)}
    (hW : (lin b : Set _) = stabL W) {Φ : Mat ℂ (g + g) → ℂ} (hΦ : Hol Φ) {η : ℝ} (hη : 0 < η)
    {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) :
    Continuous fun y => Real.log (‖Φ (cx (k * eb b y))‖ ^ 2 + η) :=
  (((continuous_comp_of_holomorphic hΦ (continuous_complexify_matrix.comp (continuous_const.mul (continuous_basisExp b)))
    fun y => complexify_mem_domain_of_symplectic (hk.mul (symplectic_basisExp hW y))).norm.pow 2).add continuous_const).log
    fun y => (add_pos_of_nonneg_of_pos (sq_nonneg _) hη).ne'

theorem exists_walk_step_in_stabilizer_orbit {W : Submodule ℝ (Ten ℝ J (g + g))} {b : Fin d → Mat ℝ (g + g)}
    (hW : (lin b : Set _) = stabL W) {Φ : Mat ℂ (g + g) → ℂ} (hΦ : Hol Φ) {η ε δ : ℝ}
    (hη : 0 < η) (hε : 0 ≤ ε) {ρ₀ Cn : ℝ}
    (hnear : ∀ (k X : Mat ℝ (g + g)) (z : ℂ), IsSymplecticMatrix k → IsInSymplecticLieAlgebra X → nm (k * X * k⁻¹) ≤ 1 →
      ‖z‖ ≤ ρ₀ → ∃ k' : Mat ℝ (g + g), IsSymplecticMatrix k' ∧ Sim (cx k * NormedSpace.exp (z • cx X)) (cx k') ∧
        nm (k' * k⁻¹ - 1) ≤ Cn * ‖z‖ ∧
        nm (cx k * NormedSpace.exp (z • cx X) * (cx k)⁻¹ - 1) ≤ 2 * ‖z‖)
    {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) {ρ c : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ ≤ ρ₀)
    (hG : Gain b k ρ c) :
    ∃ k', IsSymplecticMatrix k' ∧ nm (k' * k⁻¹ - 1) ≤ Cn * ρ ∧ (∃ T ∈ stabG (bc ℂ W),
      nm (cx k * T * (cx k)⁻¹ - 1) ≤ 2 * ρ ∧ Sim (cx k * T) (cx k')) ∧
      uu b k + ε * regularisedLogCubeIntegral Φ b η δ k + c ≤ uu b k' + ε * regularisedLogCubeIntegral Φ b η δ k' := by
  obtain ⟨X, hXb, hXn, l, hl, hlc, hlu⟩ := hG
  have hX : X ∈ stabL W := by
    have h : X ∈ (lin b : Set _) := hXb
    rw [hW] at h
    exact h
  have hnz : ∀ t, ‖circleMap 0 ρ t‖ = ρ := fun t => by
    rw [norm_circleMap_zero, abs_of_pos hρ]
  have hin : ∀ z : ℂ, ‖z‖ ≤ ρ₀ → ∀ y,
      InU (cx k * NormedSpace.exp (z • cx X) * cx (eb b y)) := by
    intro z hz y
    obtain ⟨k', hk', hs, -, -⟩ := hnear k X z hk hX.1 hXn hz
    exact InU.mul ⟨k', hk', hs⟩ (symplectic_basisExp hW y)
  let G : ℝ → (Fin d → ℝ) → ℝ := fun t y =>
    Real.log (‖Φ (cx k * NormedSpace.exp (circleMap 0 ρ t • cx X) * cx (eb b y))‖ ^ 2 + η)
  have hGc : Continuous (Function.uncurry G) := by
    have hMc : Continuous fun p : ℝ × (Fin d → ℝ) =>
        cx k * NormedSpace.exp (circleMap 0 ρ p.1 • cx X) * cx (eb b p.2) :=
      (continuous_const.mul (continuous_matrix_exp.comp
        (((continuous_circleMap 0 ρ).comp continuous_fst).smul continuous_const))).mul
        (continuous_complexify_matrix.comp ((continuous_basisExp b).comp continuous_snd))
    have hΦc := continuous_comp_of_holomorphic hΦ hMc fun p => hin _ ((hnz p.1).le.trans hρ₀) p.2
    exact ((hΦc.norm.pow 2).add continuous_const).log fun p => (add_pos_of_nonneg_of_pos (sq_nonneg _) hη).ne'
  set Q := Metric.closedBall (0 : Fin d → ℝ) δ with hQ
  have hQc : IsCompact Q := isCompact_closedBall _ _
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hjen : ∀ y, 2 * Real.pi * Real.log (‖Φ (cx (k * eb b y))‖ ^ 2 + η)
      ≤ ∫ t in Set.Ioc 0 (2 * Real.pi), G t y := by
    intro y
    have h := log_normSq_le_mean
      (f := fun z : ℂ => Φ (cx k * NormedSpace.exp (z • cx X) * cx (eb b y)))
      hρ hη (fun z hz => differentiableAt_holomorphic_comp_exp_smul hΦ _ _ _ z (hin z (hz.trans hρ₀) y))
    have h0 : Φ (cx k * NormedSpace.exp ((0 : ℂ) • cx X) * cx (eb b y))
        = Φ (cx (k * eb b y)) := by
      rw [zero_smul, NormedSpace.exp_zero, mul_one, complexifyMatrix_mul₂]
    rw [h0, intervalIntegral.integral_of_le hpi] at h
    exact h
  have hI : Integrable (Function.uncurry fun (y : Fin d → ℝ) (t : ℝ) => G t y)
      ((volume.restrict Q).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry fun (y : Fin d → ℝ) (t : ℝ) => G t y) :=
      (hGc.comp continuous_swap).congr fun p => rfl
    exact (hc.continuousOn.integrableOn_compact
      (hQc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))).mono_set
      (Set.prod_mono le_rfl Set.Ioc_subset_Icc_self)
  have hsw := integral_integral_swap hI
  have hL : Continuous fun t => ∫ y in Q, G t y :=
    continuous_parametric_integral_of_continuous hGc hQc
  have hmean : 2 * Real.pi * regularisedLogCubeIntegral Φ b η δ k ≤ ∫ t in (0 : ℝ)..2 * Real.pi, ∫ y in Q, G t y := by
    rw [intervalIntegral.integral_of_le hpi, ← hsw, regularisedLogCubeIntegral, ← integral_const_mul]
    refine integral_mono ?_ hI.integral_prod_left fun y => hjen y
    exact (continuous_const.mul (continuous_log_normSq_basisExp hW hΦ hη hk)).continuousOn.integrableOn_compact hQc
  have hex : ∃ t, c + ε * regularisedLogCubeIntegral Φ b η δ k ≤ l t + ε * ∫ y in Q, G t y := by
    by_contra hno
    push_neg at hno
    have h1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun t => l t + ε * ∫ y in Q, G t y) (g := fun _ => c + ε * regularisedLogCubeIntegral Φ b η δ k)
      (by positivity : (0 : ℝ) < 2 * Real.pi) (hl.add (continuous_const.mul hL)).continuousOn
      continuousOn_const (fun t _ => (hno t).le) ⟨0, ⟨le_rfl, hpi⟩, hno 0⟩
    rw [intervalIntegral.integral_add (hl.intervalIntegrable _ _)
      ((hL.intervalIntegrable _ _).const_mul ε), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hmean hε
    linarith
  obtain ⟨t, ht⟩ := hex
  obtain ⟨k', hk', hsim, hn1, hn2⟩ :=
    hnear k X (circleMap 0 ρ t) hk hX.1 hXn ((hnz t).le.trans hρ₀)
  have hLk' : regularisedLogCubeIntegral Φ b η δ k' = ∫ y in Q, G t y := by
    unfold regularisedLogCubeIntegral
    congr 1
    funext y
    show Real.log (‖Φ (cx (k' * eb b y))‖ ^ 2 + η) = Real.log
      (‖Φ (cx k * NormedSpace.exp (circleMap 0 ρ t • cx X) * cx (eb b y))‖ ^ 2 + η)
    have e : Φ (cx k * NormedSpace.exp (circleMap 0 ρ t • cx X) * cx (eb b y))
        = Φ (cx (k' * eb b y)) := by
      refine hΦ.2 _ _ (complexify_mem_domain_of_symplectic (hk'.mul (symplectic_basisExp hW y))) ?_
      rw [complexifyMatrix_mul₂]
      exact hsim.mul_right _
    rw [e]
  refine ⟨k', hk', hn1.trans (le_of_eq (by rw [hnz])),
    ⟨NormedSpace.exp (circleMap 0 ρ t • cx X),
      exp_mem_stabiliser_of_mem_stabiliserLie (smul_mem_stabilizerLie (complexify_mem_stabilizerLie_baseChange hX) _), hn2.trans (le_of_eq (by rw [hnz])),
      hsim⟩, ?_⟩
  rw [hLk']
  linarith [hlu t k' hk' hsim]

end MumfordTateTateForms
