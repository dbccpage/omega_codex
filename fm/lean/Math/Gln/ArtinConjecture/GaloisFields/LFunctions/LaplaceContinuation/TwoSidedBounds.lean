import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.LaplaceHolomorphic
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.InductionStep
set_option autoImplicit false
open MeasureTheory Complex Real
noncomputable section
namespace ArtinGaloisProofs.a12_s3
open ArtinGalois.AsaiFamilyMasses

theorem g0_one (x : ℂ) (u : Fin 1 → ℂ) : g0 (fun _ => x) u = (u 0 + u 0) * cexp (u 0 ^ 2 + x * u 0) := by
  simp [g0]

theorem line_zero (σ : ℝ) (t : Fin 1 → ℝ) : line σ t 0 = (σ : ℂ) + (t 0 : ℂ) * I := rfl

theorem rhs_eq (H g₀ : ℂ → ℂ) (he : ∀ u : ℂ, u.re < -1 / 2 → g₀ u = u * H u) (x : ℂ) :
    ((2 * Real.pi : ℂ) ^ 1)⁻¹ * ∫ t : Fin 1 → ℝ, g0 (fun _ => x) (line (-2) t) * H (line (-2) t 0) =
      InverseLaplaceIntegral (fun w => 2 * cexp (w ^ 2) * g₀ w) x := by
  rw [InverseLaplaceIntegral, pow_one]
  congr 1
  have hG : ∀ t : Fin 1 → ℝ, g0 (fun _ => x) (line (-2) t) * H (line (-2) t 0) =
      (fun s : ℝ => 2 * cexp ((((-2 : ℝ) : ℂ) + s * I) ^ 2) * g₀ (((-2 : ℝ) : ℂ) + s * I) *
        cexp (x * (((-2 : ℝ) : ℂ) + s * I))) (MeasurableEquiv.funUnique (Fin 1) ℝ t) := by
    intro t
    rw [g0_one]
    simp only [MeasurableEquiv.funUnique_apply]
    have h0 : (default : Fin 1) = 0 := rfl
    rw [h0, line_zero]
    have hre : ((((-2 : ℝ) : ℂ) + (t 0 : ℂ) * I)).re < -1 / 2 := by simp; norm_num
    rw [he _ hre]
    rw [show cexp ((((-2 : ℝ) : ℂ) + (t 0 : ℂ) * I) ^ 2 + x * (((-2 : ℝ) : ℂ) + (t 0 : ℂ) * I)) =
      cexp ((((-2 : ℝ) : ℂ) + (t 0 : ℂ) * I) ^ 2) * cexp (x * (((-2 : ℝ) : ℂ) + (t 0 : ℂ) * I)) from Complex.exp_add _ _]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hG)]
  exact MeasurePreserving.integral_comp' (volume_preserving_funUnique (Fin 1) ℝ)
    (fun s : ℝ => 2 * cexp ((((-2 : ℝ) : ℂ) + s * I) ^ 2) * g₀ (((-2 : ℝ) : ℂ) + s * I) *
        cexp (x * (((-2 : ℝ) : ℂ) + s * I)))

theorem abs_exp_le (v : ℝ) : |v| * Real.exp (-v ^ 2) ≤ 1 := by
  have h := Real.add_one_le_exp (v ^ 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith [sq_abs v, abs_nonneg v, sq_nonneg (|v| - 1)]

theorem lin_gauss (M η t : ℝ) : (|M| + |t|) * Real.exp (-t ^ 2 - η * t) ≤ Real.exp (η ^ 2 / 4) * (|M| + |η| / 2 + 1) := by
  set v := t + η / 2
  have e : -t ^ 2 - η * t = η ^ 2 / 4 + -v ^ 2 := by simp only [v]; ring
  rw [e, Real.exp_add]
  have ht : |t| ≤ |v| + |η| / 2 := by
    have : t = v + -(η / 2) := by simp only [v]; ring
    rw [this]; calc |v + -(η / 2)| ≤ |v| + |-(η / 2)| := abs_add_le _ _
      _ = |v| + |η| / 2 := by rw [abs_neg, abs_div, abs_two]
  have h1 := abs_exp_le v
  have h2 : Real.exp (-v ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg v])
  have h3 : 0 < Real.exp (η ^ 2 / 4) := Real.exp_pos _
  have h4 : 0 ≤ Real.exp (-v ^ 2) := (Real.exp_pos _).le
  calc (|M| + |t|) * (Real.exp (η ^ 2 / 4) * Real.exp (-v ^ 2))
      ≤ (|M| + |η| / 2 + |v|) * (Real.exp (η ^ 2 / 4) * Real.exp (-v ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp (η ^ 2 / 4) * ((|M| + |η| / 2) * Real.exp (-v ^ 2) + |v| * Real.exp (-v ^ 2)) := by ring
    _ ≤ Real.exp (η ^ 2 / 4) * ((|M| + |η| / 2) * 1 + 1) := by
        gcongr
    _ = _ := by ring

theorem norm_lineIntegral_le_exp_mul (ν : Measure (Fin 1 → ℝ)) [IsFiniteMeasure ν] (ρ : (Fin 1 → ℝ) → ℂ) (Q : ℝ)
    (hQ : ∀ t, ‖ρ t‖ ≤ Q) (M y η : ℝ) :
    ‖∫ t, g0 (fun _ => ((y : ℂ) + η * I)) (line M t) * ρ t ∂ν‖ ≤
      (2 * Q * Real.exp (M ^ 2) * Real.exp (η ^ 2 / 4) * (|M| + |η| / 2 + 1)) * (ν Set.univ).toReal *
        Real.exp (M * y) := by
  have hQ0 : 0 ≤ Q := le_trans (norm_nonneg _) (hQ 0)
  have hb : ∀ t, ‖g0 (fun _ => ((y : ℂ) + η * I)) (line M t) * ρ t‖ ≤
      (2 * Q * Real.exp (M ^ 2) * Real.exp (η ^ 2 / 4) * (|M| + |η| / 2 + 1)) * Real.exp (M * y) := by
    intro t
    rw [g0_one, line_zero, norm_mul, norm_mul, Complex.norm_exp]
    set s := t 0
    have hre : (((M : ℂ) + s * I) ^ 2 + ((y : ℂ) + η * I) * ((M : ℂ) + s * I)).re =
        M ^ 2 + M * y + (-s ^ 2 - η * s) := by simp [sq]; ring
    rw [hre]
    have hu : ‖(M : ℂ) + s * I + ((M : ℂ) + s * I)‖ ≤ 2 * (|M| + |s|) := by
      rw [← two_mul, norm_mul]; simp only [Complex.norm_ofNat]
      gcongr
      calc ‖(M : ℂ) + s * I‖ ≤ ‖(M : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
        _ = |M| + |s| := by simp
    have hl := lin_gauss M η s
    have e : Real.exp (M ^ 2 + M * y + (-s ^ 2 - η * s)) =
        Real.exp (M ^ 2) * Real.exp (M * y) * Real.exp (-s ^ 2 - η * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
    rw [e]
    calc ‖(M : ℂ) + s * I + ((M : ℂ) + s * I)‖ * (Real.exp (M ^ 2) * Real.exp (M * y) * Real.exp (-s ^ 2 - η * s)) * ‖ρ t‖
        ≤ (2 * (|M| + |s|)) * (Real.exp (M ^ 2) * Real.exp (M * y) * Real.exp (-s ^ 2 - η * s)) * Q := by
          gcongr; exact hQ t
      _ = 2 * Q * Real.exp (M ^ 2) * Real.exp (M * y) * ((|M| + |s|) * Real.exp (-s ^ 2 - η * s)) := by ring
      _ ≤ 2 * Q * Real.exp (M ^ 2) * Real.exp (M * y) * (Real.exp (η ^ 2 / 4) * (|M| + |η| / 2 + 1)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ((2 * Q * Real.exp (M ^ 2) * Real.exp (η ^ 2 / 4) * (|M| + |η| / 2 + 1)) * Real.exp (M * y)) *
        (ν Set.univ).toReal := norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hb)
    _ = _ := by ring


theorem norm_laplaceTransform_le_exp_neg {g₀ : ℂ → ℂ} {θ K K₂ A₂ Cp : ℝ} (hθ : 0 < θ)
    (hd : DifferentiableOn ℂ (fun w => 2 * cexp (w ^ 2) * g₀ w) {w | w.re < θ})
    (hg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖2 * cexp (w ^ 2) * g₀ w‖ ≤ K * Real.exp (-(w.im ^ 2) / 2))
    (hline : ∀ t : ℝ, ‖g₀ (-3 / 2 + t * I)‖ ≤ K₂ * (1 + |t|) ^ A₂)
    (hCp : ∀ v : ℝ, (1 + |v|) ^ |A₂| * Real.exp (-v ^ 2) ≤ Cp * (1 + v ^ 2)⁻¹) (y η : ℝ) :
    ‖InverseLaplaceIntegral (fun w => 2 * cexp (w ^ 2) * g₀ w) ((y : ℂ) + η * I)‖ ≤
      (Real.exp (9 / 4) * K₂ * Real.exp (η ^ 2 / 4) * (1 + |η| / 2) ^ |A₂| * Cp) * Real.exp (-3 / 2 * y) := by
  have hK₂ : 0 ≤ K₂ := by
    have h := hline 0
    have : 0 < (1 + |(0 : ℝ)|) ^ A₂ := Real.rpow_pos_of_pos (by norm_num) _
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h) this
  have hCp0 : 0 ≤ Cp := by
    have h := hCp 0
    have : 0 < (1 + |(0 : ℝ)|) ^ |A₂| * Real.exp (-(0 : ℝ) ^ 2) := by positivity
    have : 0 ≤ Cp * (1 + (0 : ℝ) ^ 2)⁻¹ := le_trans this.le h
    simpa using this
  rw [InverseLaplaceIntegral, shift hθ hd hg (σ := -3 / 2) (by norm_num) (by linarith) ((y : ℂ) + η * I), norm_mul]
  have n1 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv]; congr 1; simp [abs_of_pos Real.pi_pos]
  rw [n1]
  set D := 2 * Real.exp (9 / 4) * K₂ * Real.exp (η ^ 2 / 4) * (1 + |η| / 2) ^ |A₂| * Cp * Real.exp (-3 / 2 * y)
  have hb : ∀ s : ℝ, ‖2 * cexp ((((-3 / 2 : ℝ) : ℂ) + s * I) ^ 2) * g₀ (((-3 / 2 : ℝ) : ℂ) + s * I) *
      cexp (((y : ℂ) + η * I) * (((-3 / 2 : ℝ) : ℂ) + s * I))‖ ≤ D * (1 + (s + η / 2) ^ 2)⁻¹ := by
    intro s
    have hc : (((-3 / 2 : ℝ) : ℂ) + s * I) = -3 / 2 + s * I := by push_cast; ring
    rw [hc, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have r1 : ((-3 / 2 + (s : ℂ) * I) ^ 2).re = 9 / 4 - s ^ 2 := by simp [sq]; ring
    have r2 : (((y : ℂ) + η * I) * (-3 / 2 + (s : ℂ) * I)).re = -3 / 2 * y - η * s := by simp; ring
    rw [r1, r2]
    have hg₀ := hline s
    set v := s + η / 2
    have k1 : (1 + |s|) ^ A₂ ≤ (1 + |η| / 2) ^ |A₂| * (1 + |v|) ^ |A₂| := by
      have a1 : (1 + |s|) ^ A₂ ≤ (1 + |s|) ^ |A₂| :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s]) (le_abs_self _)
      have a2 : 1 + |s| ≤ (1 + |η| / 2) * (1 + |v|) := by
        have : |s| ≤ |v| + |η| / 2 := by
          have e : s = v + -(η / 2) := by simp only [v]; ring
          rw [e]; calc |v + -(η / 2)| ≤ |v| + |-(η / 2)| := abs_add_le _ _
            _ = |v| + |η| / 2 := by rw [abs_neg, abs_div, abs_two]
        nlinarith [abs_nonneg v, abs_nonneg η]
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact a1.trans (Real.rpow_le_rpow (by positivity) a2 (abs_nonneg _))
    have k2 : Real.exp (-s ^ 2 - η * s) = Real.exp (η ^ 2 / 4) * Real.exp (-v ^ 2) := by
      rw [← Real.exp_add]; congr 1; simp only [v]; ring
    have k3 := hCp v
    have e : ‖(2 : ℂ)‖ = 2 := by simp
    rw [e]
    calc 2 * Real.exp (9 / 4 - s ^ 2) * ‖g₀ (-3 / 2 + ↑s * I)‖ * Real.exp (-3 / 2 * y - η * s)
        ≤ 2 * Real.exp (9 / 4 - s ^ 2) * (K₂ * (1 + |s|) ^ A₂) * Real.exp (-3 / 2 * y - η * s) := by gcongr
      _ = 2 * Real.exp (9 / 4) * K₂ * Real.exp (-3 / 2 * y) * ((1 + |s|) ^ A₂ * Real.exp (-s ^ 2 - η * s)) := by
          rw [show 9 / 4 - s ^ 2 = 9 / 4 + -s ^ 2 by ring, show -3 / 2 * y - η * s = -3 / 2 * y + (-η * s) by ring,
            Real.exp_add, Real.exp_add, show -s ^ 2 - η * s = -s ^ 2 + (-η * s) by ring, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (9 / 4) * K₂ * Real.exp (-3 / 2 * y) *
            ((1 + |η| / 2) ^ |A₂| * (1 + |v|) ^ |A₂| * (Real.exp (η ^ 2 / 4) * Real.exp (-v ^ 2))) := by
          rw [k2]; gcongr
      _ = 2 * Real.exp (9 / 4) * K₂ * Real.exp (-3 / 2 * y) * Real.exp (η ^ 2 / 4) * (1 + |η| / 2) ^ |A₂| *
            ((1 + |v|) ^ |A₂| * Real.exp (-v ^ 2)) := by ring
      _ ≤ 2 * Real.exp (9 / 4) * K₂ * Real.exp (-3 / 2 * y) * Real.exp (η ^ 2 / 4) * (1 + |η| / 2) ^ |A₂| *
            (Cp * (1 + v ^ 2)⁻¹) := by gcongr
      _ = D * (1 + v ^ 2)⁻¹ := by simp only [D]; ring
  have hint : Integrable fun s : ℝ => D * (1 + (s + η / 2) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_add_right (η / 2)).const_mul D
  have hI := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hb)
  have hval : ∫ s : ℝ, D * (1 + (s + η / 2) ^ 2)⁻¹ = D * Real.pi := by
    rw [integral_const_mul, integral_add_right_eq_self (fun s : ℝ => (1 + s ^ 2)⁻¹), integral_univ_inv_one_add_sq]
  rw [hval] at hI
  calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (D * Real.pi) := by gcongr
    _ = _ := by simp only [D]; field_simp

end ArtinGaloisProofs.a12_s3
