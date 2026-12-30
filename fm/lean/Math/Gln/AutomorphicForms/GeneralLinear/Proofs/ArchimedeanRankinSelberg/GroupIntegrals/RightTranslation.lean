import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Descent

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GroupIntegralRightTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_unit_pos (t : 𝕜ˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.mpr t.ne_zero) _
theorem mdmul (x y : 𝕜) : md (x * y) = md x * md y := by simp [md, mul_pow]
theorem modulus_unit_inv (t : 𝕜ˣ) : md (t⁻¹).val = (md t.val)⁻¹ := by simp [md]
theorem detUnit_mul_right_translation {n : ℕ} (x y : GL (Fin n) 𝕜) : dt (x * y) = dt x * dt y := by simp [dt]
theorem dinv {n : ℕ} (x : GL (Fin n) 𝕜) : dt x⁻¹ = (dt x)⁻¹ := by simp [dt]
theorem det_val_eq_detUnit_val {n : ℕ} (x : GL (Fin n) 𝕜) : x.val.det = (dt x).val := rfl

theorem groupIntegral_mul_right_const [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => F x * c) = GeneralLinearIntegral μ F * c := by
  unfold GeneralLinearIntegral
  rw [← integral_mul_const]
  congr 1; funext x
  unfold ex0
  split_ifs <;> ring

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → GroupIntegralTranslationInvariant → SchwartzTranslateFourier → WeakEquationRightTranslate := by
  intro _ higi hftr 𝕜 _ _ _ μ hμ n H _ j kL kR w x₀ h a Ψ g
  obtain ⟨-, Ψ₂, -, -, h1, h2⟩ := hftr 𝕜 μ hμ n x₀⁻¹ Ψ
  have HH := h (a / dt x₀) Ψ₂ g
  set A : ℝ := md (dt x₀).val with hA
  have hA0 : 0 < A := modulus_unit_pos _
  set c : ℂ := ((A ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast (Real.rpow_pos_of_pos hA0 _).ne'
  have eL := (higi 𝕜 μ hμ n (fun x => Ψ₂ x.val * w (g * j x) * kL (a / dt x₀ * dt x) * ((md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) x₀).2.1
  have eR := (higi 𝕜 μ hμ n (fun y => MatrixFourierTransform₂ μ Ψ₂ y.val * w (g * j y⁻¹) * kR (a / dt x₀ / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) x₀⁻¹).1
  rw [← eL, ← eR] at HH
  have fL : (fun x : GL (Fin n) 𝕜 => Ψ₂ (x * x₀).val * w (g * j (x * x₀)) * kL (a / dt x₀ * dt (x * x₀)) * ((md (dt (x * x₀)).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) =
      fun x => (Ψ x.val * w (g * j x * j x₀) * kL (a * dt x) * ((md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) * c := by
    funext x
    have e1 : Ψ₂ (x * x₀).val = Ψ x.val := by
      have := h1 (x * x₀).val
      rw [this]; congr 1
      show (x * x₀).val * x₀⁻¹.val = x.val
      rw [← Units.val_mul, mul_inv_cancel_right]
    have e2 : a / dt x₀ * dt (x * x₀) = a * dt x := by rw [detUnit_mul_right_translation, mul_comm (dt x), ← mul_assoc, div_mul_cancel]
    rw [e1, e2, detUnit_mul_right_translation, Units.val_mul, mdmul, Real.mul_rpow (modulus_unit_pos _).le hA0.le, map_mul, mul_assoc g]
    push_cast; ring
  have fR : (fun y : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ₂ (x₀⁻¹ * y).val * w (g * j (x₀⁻¹ * y)⁻¹) * kR (a / dt x₀ / dt (x₀⁻¹ * y)) * ((md (dt (x₀⁻¹ * y)).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) =
      fun y => (MatrixFourierTransform₂ μ Ψ y.val * w (g * j y⁻¹ * j x₀) * kR (a / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) * c := by
    funext y
    have e1 : MatrixFourierTransform₂ μ Ψ₂ (x₀⁻¹ * y).val = ((A ^ n : ℝ) : ℂ) * MatrixFourierTransform₂ μ Ψ y.val := by
      have := h2 (x₀⁻¹ * y).val
      rw [this, det_val_eq_detUnit_val, dinv, modulus_unit_inv, inv_inv]
      congr 2
      show (x₀⁻¹)⁻¹.val * (x₀⁻¹ * y).val = y.val
      rw [← Units.val_mul]; simp
    have e2 : a / dt x₀ / dt (x₀⁻¹ * y) = a / dt y := by rw [detUnit_mul_right_translation, dinv, div_div, mul_inv_cancel_left]
    have e3 : (x₀⁻¹ * y)⁻¹ = y⁻¹ * x₀ := by simp
    have e4 : A ^ n * (A⁻¹ * md (dt y).val) ^ (((n : ℝ) + 1) / 2) = md (dt y).val ^ (((n : ℝ) + 1) / 2) * A ^ (((n : ℝ) - 1) / 2) := by
      rw [Real.mul_rpow (inv_pos.mpr hA0).le (modulus_unit_pos _).le, Real.inv_rpow hA0.le, ← Real.rpow_neg hA0.le, ← Real.rpow_natCast]
      have : A ^ (n : ℝ) * (A ^ (-(((n : ℝ) + 1) / 2)) * md (dt y).val ^ (((n : ℝ) + 1) / 2)) = md (dt y).val ^ (((n : ℝ) + 1) / 2) * A ^ ((n : ℝ) + -(((n : ℝ) + 1) / 2)) := by
        rw [Real.rpow_add hA0]; ring
      rw [this]; congr 2; ring
    have e4' := congrArg (fun r : ℝ => (r : ℂ)) e4
    simp only [Complex.ofReal_mul] at e4'
    rw [e1, e2, e3, detUnit_mul_right_translation, dinv, Units.val_mul, mdmul, modulus_unit_inv, map_mul, mul_assoc g]
    linear_combination (MatrixFourierTransform₂ μ Ψ y.val * w (g * (j y⁻¹ * j x₀)) * kR (a / dt y)) * e4'
  rw [fL, fR, groupIntegral_mul_right_const, groupIntegral_mul_right_const] at HH
  exact mul_right_cancel₀ hc0 HH

end GeneralLinearForms.Proofs₂.GroupIntegralRightTranslation
