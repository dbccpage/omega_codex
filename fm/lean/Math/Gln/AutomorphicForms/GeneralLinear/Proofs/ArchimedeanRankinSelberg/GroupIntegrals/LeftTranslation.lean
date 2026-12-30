import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.ParabolicInduction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GroupIntegralLeftTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_unit_pos (t : 𝕜ˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.mpr t.ne_zero) _
theorem mdmul (x y : 𝕜) : md (x * y) = md x * md y := by simp [md, mul_pow]
theorem modulus_unit_inv (t : 𝕜ˣ) : md (t⁻¹).val = (md t.val)⁻¹ := by simp [md]
theorem detUnit_mul_left_translation {n : ℕ} (x y : GL (Fin n) 𝕜) : dt (x * y) = dt x * dt y := by simp [dt]
theorem dinv {n : ℕ} (x : GL (Fin n) 𝕜) : dt x⁻¹ = (dt x)⁻¹ := by simp [dt]
theorem det_eq_detUnit_val {n : ℕ} (x : GL (Fin n) 𝕜) : x.val.det = (dt x).val := rfl

theorem groupIntegral_fun_mul_const [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => F x * c) = GeneralLinearIntegral μ F * c := by
  unfold GeneralLinearIntegral
  rw [← integral_mul_const]
  congr 1; funext x
  unfold ex0
  split_ifs <;> ring

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → GroupIntegralTranslationInvariant → SchwartzTranslateFourier → WeakEquationOfAtOne := by
  intro _ higi hftr 𝕜 _ _ _ μ hμ n kL kR φ H a Ψ g
  obtain ⟨Ψ₁, -, h1, h2, -, -⟩ := hftr 𝕜 μ hμ n g⁻¹ Ψ
  have HH := H (a / dt g) Ψ₁
  unfold FEa at HH
  simp only [one_mul, MonoidHom.id_apply] at HH ⊢
  set A : ℝ := md (dt g).val with hA
  have hA0 : 0 < A := modulus_unit_pos _
  set c : ℂ := ((A ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast (Real.rpow_pos_of_pos hA0 _).ne'
  have eL := (higi 𝕜 μ hμ n (fun x => Ψ₁ x.val * φ x * kL (a / dt g * dt x) * ((md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) g).1
  have eR := (higi 𝕜 μ hμ n (fun y => MatrixFourierTransform₂ μ Ψ₁ y.val * φ y⁻¹ * kR (a / dt g / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) g⁻¹).2.1
  rw [← eL, ← eR] at HH
  have fL : (fun x : GL (Fin n) 𝕜 => Ψ₁ (g * x).val * φ (g * x) * kL (a / dt g * dt (g * x)) * ((md (dt (g * x)).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) =
      fun x => (Ψ x.val * φ (g * x) * kL (a * dt x) * ((md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) * c := by
    funext x
    have e1 : Ψ₁ (g * x).val = Ψ x.val := by
      have := h1 (g * x).val
      rw [this]; congr 1
      show g⁻¹.val * (g * x).val = x.val
      rw [← Units.val_mul, inv_mul_cancel_left]
    have e2 : a / dt g * dt (g * x) = a * dt x := by rw [detUnit_mul_left_translation, ← mul_assoc, div_mul_cancel]
    rw [e1, e2, detUnit_mul_left_translation, Units.val_mul, mdmul, Real.mul_rpow hA0.le (modulus_unit_pos _).le]
    push_cast; ring
  have fR : (fun y : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ₁ (y * g⁻¹).val * φ (y * g⁻¹)⁻¹ * kR (a / dt g / dt (y * g⁻¹)) * ((md (dt (y * g⁻¹)).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) =
      fun y => (MatrixFourierTransform₂ μ Ψ y.val * φ (g * y⁻¹) * kR (a / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) * c := by
    funext y
    have e1 : MatrixFourierTransform₂ μ Ψ₁ (y * g⁻¹).val = ((A ^ n : ℝ) : ℂ) * MatrixFourierTransform₂ μ Ψ y.val := by
      have := h2 (y * g⁻¹).val
      rw [this, det_eq_detUnit_val, dinv, modulus_unit_inv, inv_inv]
      congr 2
      show (y * g⁻¹).val * (g⁻¹)⁻¹.val = y.val
      rw [← Units.val_mul]; simp
    have e2 : a / dt g / dt (y * g⁻¹) = a / dt y := by rw [detUnit_mul_left_translation, dinv, div_div, mul_comm (dt y), mul_inv_cancel_left]
    have e3 : (y * g⁻¹)⁻¹ = g * y⁻¹ := by simp
    have e4 : A ^ n * (md (dt y).val * A⁻¹) ^ (((n : ℝ) + 1) / 2) = md (dt y).val ^ (((n : ℝ) + 1) / 2) * A ^ (((n : ℝ) - 1) / 2) := by
      rw [Real.mul_rpow (modulus_unit_pos _).le (inv_pos.mpr hA0).le, Real.inv_rpow hA0.le, ← Real.rpow_neg hA0.le, ← Real.rpow_natCast]
      have : A ^ (n : ℝ) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) * A ^ (-(((n : ℝ) + 1) / 2))) = md (dt y).val ^ (((n : ℝ) + 1) / 2) * A ^ ((n : ℝ) + -(((n : ℝ) + 1) / 2)) := by
        rw [Real.rpow_add hA0]; ring
      rw [this]; congr 2; ring
    have e4' := congrArg (fun r : ℝ => (r : ℂ)) e4
    simp only [Complex.ofReal_mul] at e4'
    rw [e1, e2, e3, detUnit_mul_left_translation, dinv, Units.val_mul, mdmul, modulus_unit_inv]
    linear_combination (MatrixFourierTransform₂ μ Ψ y.val * φ (g * y⁻¹) * kR (a / dt y)) * e4'
  rw [fL, fR, groupIntegral_fun_mul_const, groupIntegral_fun_mul_const] at HH
  exact mul_right_cancel₀ hc0 HH

end GeneralLinearForms.Proofs₂.GroupIntegralLeftTranslation
