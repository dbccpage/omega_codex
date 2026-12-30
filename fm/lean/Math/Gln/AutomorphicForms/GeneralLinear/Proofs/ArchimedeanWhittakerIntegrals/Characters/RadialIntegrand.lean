import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterPolarCoordinates
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

lemma dpos : 0 < dd 𝕜 := Module.finrank_pos

lemma aux (H : ℝ → ℂ) (y : ℝ) (_hy : y ∈ Ioi (0 : ℝ)) :
    y ^ (dd 𝕜 - 1) • H (y ^ dd 𝕜) = y ^ ((dd 𝕜 : ℝ) - 1) • H (y ^ (dd 𝕜 : ℝ)) := by
  have h1 : ((dd 𝕜 : ℝ) - 1) = ((dd 𝕜 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (dpos (𝕜 := 𝕜))]; simp
  rw [h1, Real.rpow_natCast, Real.rpow_natCast]

lemma integrable_comp_modulus_of_integrableOn_Ioi (H : ℝ → ℂ) (hH : IntegrableOn H (Ioi 0)) : Integrable (fun t : 𝕜 => H (md t)) μ := by
  have h := (integrable_fun_norm_addHaar μ (f := fun y => H (y ^ dd 𝕜))).2 ?_
  · exact h
  · have hp : (dd 𝕜 : ℝ) ≠ 0 := by exact_mod_cast (dpos (𝕜 := 𝕜)).ne'
    have h2 := (integrableOn_Ioi_comp_rpow_iff' H hp).2 hH
    refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioi
    exact (aux (𝕜 := 𝕜) H y hy).symm

lemma rad (H : ℝ → ℂ) : ∫ t : 𝕜, H (md t) ∂μ = (μ.real (Metric.ball 0 1) : ℂ) * ∫ r in Ioi (0 : ℝ), H r := by
  have h := integral_fun_norm_addHaar μ (fun y => H (y ^ dd 𝕜))
  have hp : (dd 𝕜 : ℝ) ≠ 0 := by exact_mod_cast (dpos (𝕜 := 𝕜)).ne'
  have h2 := integral_comp_rpow_Ioi H hp
  have h3 : ∫ y in Ioi (0 : ℝ), y ^ (dd 𝕜 - 1) • H (y ^ dd 𝕜) = ((dd 𝕜 : ℝ) : ℂ)⁻¹ * ∫ r in Ioi (0 : ℝ), H r := by
    rw [← h2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    rw [aux (𝕜 := 𝕜) H y hy, abs_of_pos (by exact_mod_cast dpos (𝕜 := 𝕜)), mul_smul, Complex.real_smul, Complex.real_smul,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hp), one_mul]
  have h4 : (fun t : 𝕜 => H (md t)) = fun t : 𝕜 => H (‖t‖ ^ dd 𝕜) := rfl
  rw [h4, h]
  change dd 𝕜 • μ.real (Metric.ball 0 1) • (∫ y in Ioi (0 : ℝ), y ^ (dd 𝕜 - 1) • H (y ^ dd 𝕜)) = _
  rw [h3, nsmul_eq_mul, Complex.real_smul]
  have : ((dd 𝕜 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast at this ⊢
  field_simp

lemma cpos : 0 < μ.real (Metric.ball (0 : 𝕜) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne

lemma integrand (G : ℝ → ℂ) : (fun t : 𝕜 => (if h : t = 0 then 0 else (fun u : 𝕜ˣ => G (md u.val)) (Units.mk0 t h)) / md t)
    = fun t : 𝕜 => (fun r : ℝ => G r / r) (md t) := by
  funext t
  by_cases h : t = 0
  · subst h
    have : md (0 : 𝕜) = 0 := by simp [md, (dpos (𝕜 := 𝕜)).ne']
    simp [this]
  · simp [h]

end GeneralLinearForms.Proofs₂.CharacterPolarCoordinates
