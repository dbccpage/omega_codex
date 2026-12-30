import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.RadialIntegrability

open Filter Complex MeasureTheory Set
open scoped Topology Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformInversion
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.ArchimedeanMellinTransform

section
variable (𝕜 : Type) [RCLike 𝕜]

theorem tne (u : ℝ) : ((Real.exp (u / dd 𝕜) : ℝ) : 𝕜) ≠ 0 := by simp [Real.exp_ne_zero]

def tu (u : ℝ) : 𝕜ˣ := Units.mk0 _ (tne 𝕜 u)

theorem dpos : 0 < dd 𝕜 := Module.finrank_pos

theorem md_tu_eq_exp (u : ℝ) : md (tu 𝕜 u).val = Real.exp u := by
  simp only [md, tu, Units.val_mk0, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_nat_mul]
  congr 1
  have : (dd 𝕜 : ℝ) ≠ 0 := by exact_mod_cast (dpos 𝕜).ne'
  field_simp

theorem continuous_tu : Continuous (tu 𝕜) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun u : ℝ => ((Real.exp (u / dd 𝕜) : ℝ) : 𝕜)
    exact RCLike.continuous_ofReal.comp (by fun_prop)
  · show Continuous fun u : ℝ => (((tu 𝕜 u)⁻¹ : 𝕜ˣ) : 𝕜)
    have : (fun u : ℝ => (((tu 𝕜 u)⁻¹ : 𝕜ˣ) : 𝕜)) = fun u : ℝ => ((Real.exp (-(u / dd 𝕜)) : ℝ) : 𝕜) := by
      ext u
      rw [Units.val_inv_eq_inv_val, Real.exp_neg]
      simp [tu]
    rw [this]
    exact RCLike.continuous_ofReal.comp (by fun_prop)
end

variable {𝕜 : Type} [RCLike 𝕜]

theorem shape (hch : ModulusCharacterKernelRules) (i : ℤ) (f : 𝕜ˣ → ℂ)
    (hf : ∀ u t : 𝕜ˣ, ‖u.val‖ = 1 → f (u * t) = ch (i, 0) u * f t) (t : 𝕜ˣ) :
    f t = ch (i, 0) t * (f (tu 𝕜 (Real.log (md t.val))) / ch (i, 0) (tu 𝕜 (Real.log (md t.val)))) := by
  obtain ⟨-, hpos, -, hx, -, -, -, -⟩ := hch 𝕜
  set w := tu 𝕜 (Real.log (md t.val)) with hw
  have h1 : md w.val = md t.val := by rw [hw, md_tu_eq_exp, Real.exp_log (hpos _ t.ne_zero)]
  have h2 : ‖w.val‖ = ‖t.val‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (dpos 𝕜).ne').1 h1
  have h3 : ‖(t * w⁻¹).val‖ = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, h2]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.2 t.ne_zero)
  have h4 : t = (t * w⁻¹) * w := by simp
  have h5 := hf _ w h3
  rw [← h4] at h5
  have h6 := ((hx (i, 0)).2.2 (t * w⁻¹) w).1
  rw [← h4] at h6
  have h7 := ((hx (i, 0)).2.2 w w).2.1
  rw [h5, h6]
  field_simp

theorem core [MeasurableSpace 𝕜] (μ : Measure 𝕜) (hch : ModulusCharacterKernelRules) (c : ℝ) (hc : 0 < c)
    (hp : ∀ (i : ℤ) (F : ℝ → ℂ), UnitsIntegral μ (fun t : 𝕜ˣ => ch (i, 0) t * F (md t.val)) =
        (if wt 𝕜 i = 0 then c * ∫ r in Ioi (0 : ℝ), F r / r else 0) ∧
      (ContinuousOn F (Ioi 0) → IntegrableOn (fun r => F r / r) (Ioi 0) → IUc μ fun t : 𝕜ˣ => ch (i, 0) t * F (md t.val)))
    (i : ℤ) (f : 𝕜ˣ → ℂ) (σ : ℝ) (fc : Continuous f)
    (hf : ∀ u t : 𝕜ˣ, ‖u.val‖ = 1 → f (u * t) = ch (i, 0) u * f t)
    (h1 : IUc μ (fun t => f t / ch (i, σ) t))
    (h2 : Integrable (fun y : ℝ => UnitsMellinTransform μ f (i, σ + y * I))) (t : 𝕜ˣ) :
    ((2 * π * c : ℝ) : ℂ) * f t = ∫ y : ℝ, UnitsMellinTransform μ f (i, σ + y * I) * ch (i, σ + y * I) t := by
  obtain ⟨-, -, -, hx, -, -, -, -⟩ := hch 𝕜
  set ψ : ℝ → ℂ := fun u => f (tu 𝕜 u) / ch (i, 0) (tu 𝕜 u) with hψ
  have ψc : Continuous ψ := (fc.comp (continuous_tu 𝕜)).div ((hx (i, 0)).1.comp (continuous_tu 𝕜))
    fun u => ((hx (i, 0)).2.2 _ (tu 𝕜 u)).2.1
  have hq : ∀ (z : ℂ) (t : 𝕜ˣ), f t / ch (i, z) t =
      (fun u : ℝ => ψ u * exp (-(z * u))) (Real.log (md t.val)) := by
    intro z t
    have h7 := ((hx (i, 0)).2.2 t t).2.1
    rw [((hx (i, z)).2.2 t t).2.2.2.2.2, shape hch i f hf t]
    simp only [exp_neg]
    field_simp
    rfl
  set h : ℝ → ℂ := fun u => ψ u * exp (-(σ * u)) with hh
  have hcn : Continuous h := ψc.mul (by fun_prop)
  have hi : Integrable h := integrable_of_unitsIntegrable_comp_log_modulus μ hch c hc hp h (by simpa only [hq] using h1)
  have hM : ∀ y : ℝ, UnitsMellinTransform μ f (i, σ + y * I) = c * RealLineFourierIntegral h (-y) := by
    intro y
    rw [UnitsMellinTransform]
    simp only [hq]
    refine (unitsIntegral_comp_log_modulus μ hch c hp (fun u : ℝ => ψ u * exp (-((σ + y * I) * u)))).trans ?_
    rw [RealLineFourierIntegral]
    congr 2; ext u
    rw [hh]; simp only
    rw [mul_assoc, ← exp_add]
    congr 2; push_cast; ring
  have hH : Integrable (RealLineFourierIntegral h) := by
    have := (h2.const_mul (c : ℂ)⁻¹).comp_neg
    convert this using 1
    ext y
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [hM]; simp only [neg_neg]; field_simp
  set L := Real.log (md t.val) with hL
  have key := inv' h hcn hi hH L
  rw [← integral_neg_eq_self] at key
  have : ∀ y : ℝ, UnitsMellinTransform μ f (i, σ + y * I) * ch (i, σ + y * I) t =
      (c * ch (i, 0) t * exp (σ * L)) * (RealLineFourierIntegral h (-y) * exp (-(L * I * ((-y : ℝ) : ℂ)))) := by
    intro y
    rw [hM, ((hx (i, σ + y * I)).2.2 t t).2.2.2.2.2]
    simp only
    rw [add_mul, exp_add]
    have : -((L : ℂ) * I * ((-y : ℝ) : ℂ)) = y * I * L := by push_cast; ring
    rw [this]; ring
  simp_rw [this]
  rw [integral_const_mul, key, shape hch i f hf t, hh]
  simp only
  rw [exp_neg]
  have := exp_ne_zero ((σ : ℂ) * L)
  push_cast
  field_simp
  exact mul_div_assoc _ _ _

theorem main : ModulusCharacterKernelRules → St_pol → OneWeightMellinInversion := by
  intro hch polarization_condition 𝕜 _ _ _ μ hμ
  obtain ⟨c, hc, hp⟩ := polarization_condition 𝕜 μ hμ
  refine ⟨((2 * π * c : ℝ) : ℂ), ?_, fun i f σ fc hf h1 h2 t => core μ hch c hc hp i f σ fc hf h1 h2 t⟩
  exact_mod_cast (by positivity : (2 * π * c : ℝ) ≠ 0)

end GeneralLinearForms.Proofs₂.MellinTransformInversion
