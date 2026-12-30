import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.TwoSidedBounds
set_option autoImplicit false
open MeasureTheory Complex Real
noncomputable section
namespace ArtinGaloisProofs.a12_s3
open ArtinGalois.AsaiFamilyMasses

theorem strip_open (a b : ℝ) : IsOpen {w : ℂ | a < w.re ∧ w.re < b} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem strip_conn (a b : ℝ) : IsPreconnected {w : ℂ | a < w.re ∧ w.re < b} :=
  ((convex_halfSpace_re_gt (r := a)).inter (convex_halfSpace_re_lt (r := b))).isPreconnected

set_option maxHeartbeats 800000 in
theorem lap_holds : ∀ (M M₁ θ A₂ : ℝ), 0 < θ → θ < M → M₁ < M → ∃ c₀ : ℝ, 0 ≤ c₀ ∧
    ∀ (ν : Measure (Fin 1 → ℝ)) (ρ : (Fin 1 → ℝ) → ℂ) (H g₀ : ℂ → ℂ) (Q K K₂ : ℝ),
      IsFiniteMeasure ν → AEStronglyMeasurable ρ ν → (∀ t, ‖ρ t‖ ≤ Q) →
      DifferentiableOn ℂ g₀ {u | u.re < θ} → (∀ u : ℂ, u.re < -1 / 2 → g₀ u = u * H u) →
      (∀ u : ℂ, -2 ≤ u.re → u.re ≤ θ / 2 → ‖g₀ u‖ ≤ K * Real.exp (u.im ^ 2 / 2)) →
      (∀ t : ℝ, ‖g₀ (-3 / 2 + t * I)‖ ≤ K₂ * (1 + |t|) ^ A₂) →
      (∀ x : Fin 1 → ℂ, ∫ t, g0 x (line M t) * ρ t ∂ν =
        ((2 * Real.pi : ℂ) ^ 1)⁻¹ * ∫ t, g0 x (line (-2) t) * H (line (-2) t 0)) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < M} ∧
        (∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * H u) ∧
        ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M₁ → ‖g u‖ ≤ c₀ * (Q * (ν Set.univ).toReal + K₂) * (1 + ‖u‖) ^ (|A₂| + 2) := by
  intro M M₁ θ A₂ hθ hθM hM₁
  set δ := min (1 / 2 : ℝ) (M - M₁) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  obtain ⟨Cδ, hCδ0, hCδ⟩ := exp_abs_inv hδ
  obtain ⟨Cp, hCp0, hCp⟩ := poly_exp |A₂|
  refine ⟨Cδ * Real.pi * (Real.exp (M ^ 2) * (|M| + 1) + Real.exp (9 / 4) * Cp), by positivity, ?_⟩
  intro ν ρ H g₀ Q K K₂ hν hρ hQ hd he hgr hline hEq
  have hK : 0 ≤ K := by
    have h := hgr (-1) (by norm_num) (by norm_num; linarith)
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h) (Real.exp_pos _)
  have hQ0 : 0 ≤ Q := le_trans (norm_nonneg _) (hQ 0)
  have hK₂ : 0 ≤ K₂ := by
    have h := hline 0
    have : 0 < (1 + |(0 : ℝ)|) ^ A₂ := Real.rpow_pos_of_pos (by norm_num) _
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h) this
  set ν' := (ν Set.univ).toReal
  have hν' : 0 ≤ ν' := ENNReal.toReal_nonneg
  set Φ : ℂ → ℂ := fun w => 2 * cexp (w ^ 2) * g₀ w with hΦ
  have hΦd : DifferentiableOn ℂ Φ {w | w.re < θ} := fun w hw =>
    (((differentiableAt_const (2 : ℂ)).mul (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => cexp (w ^ 2)) w)).differentiableWithinAt).mul (hd w hw)
  have hΦg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖2 * cexp (w ^ 2) * g₀ w‖ ≤
      (2 * K * Real.exp ((2 + θ) ^ 2)) * Real.exp (-(w.im ^ 2) / 2) := by
    intro w h1 h2
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq]
    rw [hre]
    have hr2 : w.re ^ 2 ≤ (2 + θ) ^ 2 := by nlinarith
    have e : ‖(2 : ℂ)‖ = 2 := by simp
    rw [e]
    calc 2 * Real.exp (w.re ^ 2 - w.im ^ 2) * ‖g₀ w‖ ≤ 2 * Real.exp ((2 + θ) ^ 2 - w.im ^ 2) * (K * Real.exp (w.im ^ 2 / 2)) := by
          gcongr; exact hgr w h1 h2
      _ = _ := by
          rw [show (2 + θ) ^ 2 - w.im ^ 2 = (2 + θ) ^ 2 + (-(w.im ^ 2) / 2 - w.im ^ 2 / 2) by ring, Real.exp_add,
            Real.exp_sub]
          field_simp
  have hTh : ∀ x : ℂ, InverseLaplaceIntegral Φ x = ∫ t, g0 (fun _ => x) (line M t) * ρ t ∂ν := fun x =>
    ((hEq (fun _ => x)).trans (rhs_eq H g₀ he x)).symm
  set AL : ℝ → ℝ := fun η => 2 * Q * Real.exp (M ^ 2) * Real.exp (η ^ 2 / 4) * (|M| + |η| / 2 + 1) * ν' with hAL
  set BR : ℝ → ℝ := fun η => Real.exp (9 / 4) * K₂ * Real.exp (η ^ 2 / 4) * (1 + |η| / 2) ^ |A₂| * Cp with hBR
  have hL : ∀ η y : ℝ, ‖InverseLaplaceIntegral Φ ((y : ℂ) + η * I)‖ ≤ AL η * Real.exp (M * y) := by
    intro η y; rw [hTh]; exact norm_lineIntegral_le_exp_mul ν ρ Q hQ M y η
  have hR : ∀ η y : ℝ, ‖InverseLaplaceIntegral Φ ((y : ℂ) + η * I)‖ ≤ BR η * Real.exp (-3 / 2 * y) := fun η y =>
    norm_laplaceTransform_le_exp_neg hθ hΦd hΦg hline hCp y η
  have hcont : ∀ η : ℝ, Continuous fun y : ℝ => InverseLaplaceIntegral Φ ((y : ℂ) + η * I) := by
    intro η
    have e : (fun y : ℝ => InverseLaplaceIntegral Φ ((y : ℂ) + η * I)) = fun y : ℝ => (2 * Real.pi : ℂ)⁻¹ * cexp ((((-1 : ℝ) * y : ℝ)) : ℂ) *
        FourierTransform.fourier (fun s : ℝ => Φ (((-1 : ℝ) : ℂ) + s * I) * cexp ((η * I) * (((-1 : ℝ) : ℂ) + s * I))) (-y / (2 * Real.pi)) := by
      funext y; exact Th_fourier hθ hΦd hΦg (σ := -1) (by norm_num) (by linarith) η y
    rw [e]
    exact (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).mul
      ((fourier_cont (psi_int hθ hΦd hΦg (σ := -1) (by norm_num) (by linarith) η)).comp (by fun_prop))
  set Lη : ℝ → ℂ → ℂ := fun η w => ∫ y : ℝ, InverseLaplaceIntegral Φ ((y : ℂ) + η * I) * cexp (-w * y) with hLη
  set gη : ℝ → ℂ → ℂ := fun η w => Lη η w * cexp (-w ^ 2 - η * I * w) / 2 with hgη
  have hLd : ∀ η : ℝ, DifferentiableOn ℂ (Lη η) {w | -2 < w.re ∧ w.re < M} := by
    intro η
    obtain ⟨C₂, -, hC₂⟩ := Th_bound hθ hΦd hΦg (σ := -2) le_rfl (by linarith) η
    exact lap_diff (hcont η) (hL η) hC₂
  have hgd : ∀ η : ℝ, DifferentiableOn ℂ (gη η) {w | -2 < w.re ∧ w.re < M} := by
    intro η
    exact ((hLd η).mul (Differentiable.differentiableOn (by fun_prop))).div_const 2
  have hgeq : ∀ (η : ℝ) (w : ℂ), -2 < w.re → w.re < θ / 2 → gη η w = g₀ w := by
    intro η w h1 h2
    have hinv := Th_inv hθ hΦd hΦg h1 h2 η w.im
    rw [Complex.re_add_im] at hinv
    simp only [gη, Lη]
    rw [hinv]
    simp only [Φ]
    have e : cexp (w ^ 2) * cexp (↑η * I * w) * cexp (-w ^ 2 - ↑η * I * w) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    calc 2 * cexp (w ^ 2) * g₀ w * cexp (↑η * I * w) * cexp (-w ^ 2 - ↑η * I * w) / 2
        = g₀ w * (cexp (w ^ 2) * cexp (↑η * I * w) * cexp (-w ^ 2 - ↑η * I * w)) := by ring
      _ = g₀ w := by rw [e, mul_one]
  refine ⟨gη 0, hgd 0, fun u h1 h2 => (hgeq 0 u h1 (by linarith)).trans (he u h2), fun u h1 h2 => ?_⟩
  set τ := u.im
  set η := -2 * τ
  have hS := strip_open (-2) M
  have hid : Set.EqOn (gη 0) (gη η) {w : ℂ | -2 < w.re ∧ w.re < M} := by
    have hV : IsOpen {w : ℂ | -2 < w.re ∧ w.re < θ / 2} := strip_open _ _
    have hm : (-1 : ℂ) ∈ {w : ℂ | -2 < w.re ∧ w.re < θ / 2} :=
      ⟨by simp only [Complex.neg_re, Complex.one_re]; norm_num, by simp only [Complex.neg_re, Complex.one_re]; linarith⟩
    have hm' : (-1 : ℂ) ∈ {w : ℂ | -2 < w.re ∧ w.re < M} :=
      ⟨by simp only [Complex.neg_re, Complex.one_re]; norm_num, by simp only [Complex.neg_re, Complex.one_re]; linarith⟩
    refine ((hgd 0).analyticOnNhd hS).eqOn_of_preconnected_of_eventuallyEq ((hgd η).analyticOnNhd hS) (strip_conn _ _)
      hm' ?_
    exact Filter.eventuallyEq_of_mem (hV.mem_nhds hm) fun w (hw : -2 < w.re ∧ w.re < θ / 2) =>
      (hgeq 0 w hw.1 hw.2).trans (hgeq η w hw.1 hw.2).symm
  rw [hid ⟨by linarith, by linarith⟩]
  have hALn : 0 ≤ AL η := by simp only [AL]; positivity
  have hBRn : 0 ≤ BR η := by simp only [BR]; positivity
  have hLb : ‖Lη η u‖ ≤ (AL η + BR η) * (Cδ * Real.pi) := by
    have hpt : ∀ y : ℝ, ‖InverseLaplaceIntegral Φ ((y : ℂ) + η * I) * cexp (-u * y)‖ ≤ (|AL η| + |BR η|) * Real.exp (-δ * |y|) :=
      lap_term (hL η) (hR η) (a := -3 / 2) (b := M) (ε := δ)
        (by have := min_le_left (1 / 2 : ℝ) (M - M₁); linarith) (by have := min_le_right (1 / 2 : ℝ) (M - M₁); linarith)
    have hI := norm_integral_le_of_norm_le (real_int hδ _) (Filter.Eventually.of_forall hpt)
    rw [abs_of_nonneg hALn, abs_of_nonneg hBRn] at hI
    refine hI.trans ?_
    have hmono : ∫ y : ℝ, (AL η + BR η) * Real.exp (-δ * |y|) ≤ ∫ y : ℝ, (AL η + BR η) * (Cδ * (1 + y ^ 2)⁻¹) :=
      integral_mono (real_int hδ _) ((integrable_inv_one_add_sq.const_mul Cδ).const_mul _)
        fun y => mul_le_mul_of_nonneg_left (hCδ y) (by positivity)
    refine hmono.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
  have hE : ‖cexp (-u ^ 2 - η * I * u)‖ = Real.exp (-u.re ^ 2) * Real.exp (-τ ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]; congr 1; simp only [η, τ]; simp [sq]; ring
  simp only [gη]
  rw [norm_div, norm_mul, hE]
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [n2]
  have hτ : |τ| ≤ ‖u‖ := by simpa using abs_im_le_norm u
  have hη2 : η ^ 2 / 4 = τ ^ 2 := by simp only [η]; ring
  have hηa : |η| / 2 = |τ| := by simp only [η]; rw [abs_mul]; norm_num
  set Y := (1 + ‖u‖) ^ (|A₂| + 2)
  have hu1 : 1 ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
  have hY1 : 1 + ‖u‖ ≤ Y := by
    simpa using Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ |A₂| + 2 by linarith [abs_nonneg A₂])
  have hY2 : (1 + |τ|) ^ |A₂| ≤ Y :=
    (Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith))
  have hre : Real.exp (-u.re ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u.re])
  have hA' : AL η * Real.exp (-τ ^ 2) ≤ 2 * Q * ν' * Real.exp (M ^ 2) * (|M| + 1) * Y := by
    simp only [AL]
    rw [hη2, hηa]
    have e : 2 * Q * Real.exp (M ^ 2) * Real.exp (τ ^ 2) * (|M| + |τ| + 1) * ν' * Real.exp (-τ ^ 2) =
        2 * Q * ν' * Real.exp (M ^ 2) * (|M| + |τ| + 1) := by
      rw [show 2 * Q * Real.exp (M ^ 2) * Real.exp (τ ^ 2) * (|M| + |τ| + 1) * ν' * Real.exp (-τ ^ 2) =
        2 * Q * ν' * Real.exp (M ^ 2) * (|M| + |τ| + 1) * (Real.exp (τ ^ 2) * Real.exp (-τ ^ 2)) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [e]
    have : |M| + |τ| + 1 ≤ (|M| + 1) * Y := by
      nlinarith [abs_nonneg M, abs_nonneg τ]
    calc 2 * Q * ν' * Real.exp (M ^ 2) * (|M| + |τ| + 1) ≤ 2 * Q * ν' * Real.exp (M ^ 2) * ((|M| + 1) * Y) := by gcongr
      _ = _ := by ring
  have hB' : BR η * Real.exp (-τ ^ 2) ≤ Real.exp (9 / 4) * K₂ * Cp * Y := by
    simp only [BR]
    rw [hη2, hηa]
    rw [show Real.exp (9 / 4) * K₂ * Real.exp (τ ^ 2) * (1 + |τ|) ^ |A₂| * Cp * Real.exp (-τ ^ 2) =
      Real.exp (9 / 4) * K₂ * Cp * (1 + |τ|) ^ |A₂| * (Real.exp (τ ^ 2) * Real.exp (-τ ^ 2)) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    gcongr
  have hLn : 0 ≤ ‖Lη η u‖ := norm_nonneg _
  calc ‖Lη η u‖ * (Real.exp (-u.re ^ 2) * Real.exp (-τ ^ 2)) / 2
      ≤ ((AL η + BR η) * (Cδ * Real.pi)) * (1 * Real.exp (-τ ^ 2)) / 2 := by gcongr
    _ = (Cδ * Real.pi) * (AL η * Real.exp (-τ ^ 2) + BR η * Real.exp (-τ ^ 2)) / 2 := by ring
    _ ≤ (Cδ * Real.pi) * (2 * Q * ν' * Real.exp (M ^ 2) * (|M| + 1) * Y + Real.exp (9 / 4) * K₂ * Cp * Y) / 2 := by gcongr
    _ ≤ Cδ * Real.pi * (Real.exp (M ^ 2) * (|M| + 1) + Real.exp (9 / 4) * Cp) * (Q * ν' + K₂) * Y := by
        have hY0 : 0 ≤ Y := by positivity
        have a1 : 0 ≤ Real.exp (M ^ 2) * (|M| + 1) := by positivity
        have a2 : 0 ≤ Real.exp (9 / 4) * Cp := by positivity
        have a3 : 0 ≤ Q * ν' := mul_nonneg hQ0 hν'
        have key : (2 * Q * ν' * Real.exp (M ^ 2) * (|M| + 1) * Y + Real.exp (9 / 4) * K₂ * Cp * Y) / 2 ≤
            (Real.exp (M ^ 2) * (|M| + 1) + Real.exp (9 / 4) * Cp) * (Q * ν' + K₂) * Y := by
          rw [← sub_nonneg]
          have e : (Real.exp (M ^ 2) * (|M| + 1) + Real.exp (9 / 4) * Cp) * (Q * ν' + K₂) * Y -
              (2 * Q * ν' * Real.exp (M ^ 2) * (|M| + 1) * Y + Real.exp (9 / 4) * K₂ * Cp * Y) / 2 =
              (Real.exp (M ^ 2) * (|M| + 1)) * K₂ * Y + (Real.exp (9 / 4) * Cp) * (Q * ν') * Y +
                (Real.exp (9 / 4) * Cp) * K₂ * Y / 2 := by ring
          rw [e]; positivity
        calc Cδ * Real.pi * (2 * Q * ν' * Real.exp (M ^ 2) * (|M| + 1) * Y + Real.exp (9 / 4) * K₂ * Cp * Y) / 2
            = Cδ * Real.pi * ((2 * Q * ν' * Real.exp (M ^ 2) * (|M| + 1) * Y + Real.exp (9 / 4) * K₂ * Cp * Y) / 2) := by ring
          _ ≤ Cδ * Real.pi * ((Real.exp (M ^ 2) * (|M| + 1) + Real.exp (9 / 4) * Cp) * (Q * ν' + K₂) * Y) := by gcongr
          _ = _ := by ring

end ArtinGaloisProofs.a12_s3
