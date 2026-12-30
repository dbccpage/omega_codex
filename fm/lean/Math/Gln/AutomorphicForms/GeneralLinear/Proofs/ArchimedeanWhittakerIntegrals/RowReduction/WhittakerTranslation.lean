import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.DeterminantLemmas

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem functional_equation_translate [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (higi : ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant) (hftr : ArchimedeanRankinSelberg.SchwartzTranslateFourier)
    (W : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) (kL kR : 𝕜ˣ → ℂ) (h : FEk μ (MonoidHom.id _) kL kR W) :
    FEk μ (MonoidHom.id _) kL kR fun x => W (x * g) := by
  intro a Ψ h0
  obtain ⟨-, Ψ₂, -, -, hΨ, hF⟩ := hftr 𝕜 μ hμ n g⁻¹ Ψ
  have hm : 0 < md (dt g).val := md_pos _
  have key := h (a / dt g) Ψ₂ h0
  simp only [MonoidHom.id_apply] at key
  have a4 : (((md (dt g).val) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) * (((md (dt g).val) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.rpow_add hm]; simp
  have b5 : (((md (dt g).val) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (((md (dt g).val) ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) = (((md (dt g).val) ^ n : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.rpow_add hm, ← Real.rpow_natCast]; congr 2; ring
  obtain ⟨FL, hFL⟩ : ∃ F : GL (Fin n) 𝕜 → ℂ, F = fun z : GL (Fin n) 𝕜 => Ψ₂ z.val * W (h0 * z) * kL (a / dt g * dt z) * ((md (dt z).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨FR, hFR⟩ : ∃ F : GL (Fin n) 𝕜 → ℂ, F = fun z : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ z.val * W (h0 * z⁻¹ * g) * kR (a / dt z) * ((md (dt z).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hL : (fun x : GL (Fin n) 𝕜 => Ψ x.val * W (h0 * x * g) * kL (a * dt x) * ((md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) =
      fun x => (((md (dt g).val) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) *
        FL (x * g) := by
    funext x
    rw [hFL]
    simp only
    have a0 : of.symm (of ((x * g).val : Mx n 𝕜) * (g⁻¹).val) = (x.val : Mx n 𝕜) := by
      show ((x * g).val * g⁻¹.val : Matrix (Fin n) (Fin n) 𝕜) = x.val
      rw [← Units.val_mul, mul_inv_cancel_right]
    have a1 : Ψ₂ (x * g).val = Ψ x.val := (hΨ _).trans (congrArg Ψ a0)
    have a2 : a / dt g * dt (x * g) = a * dt x := by rw [detUnit_mul₃, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right]
    have a3 : md (dt (x * g)).val ^ (((n : ℝ) - 1) / 2) = md (dt x).val ^ (((n : ℝ) - 1) / 2) * (md (dt g).val) ^ (((n : ℝ) - 1) / 2) := by
      rw [detUnit_mul₃, Units.val_mul, modulus_mul_eq₂, Real.mul_rpow (md_pos _).le hm.le]
    rw [a1, a2, a3, mul_assoc h0, ofReal_mul]
    linear_combination (-(Ψ x.val * W (h0 * (x * g)) * kL (a * dt x) * ((md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ))) * a4
  have hR : (fun y : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ₂ y.val * W (h0 * y⁻¹) * kR (a / dt g / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) =
      fun y => (((md (dt g).val) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
        FR (g * y) := by
    funext y
    rw [hFR]
    simp only
    have b0 : (g⁻¹).val.det = ((dt g).val)⁻¹ := by
      rw [← detUnit_val₃, show dt g⁻¹ = (dt g)⁻¹ from map_inv _ g, Units.val_inv_eq_inv_val]
    have b1 : MatrixFourierTransform₂ μ Ψ₂ y.val = (((md (dt g).val) ^ n : ℝ) : ℂ) * MatrixFourierTransform₂ μ Ψ (g * y).val := by
      refine (hF _).trans ?_
      rw [b0, modulus_inv_eq, inv_inv, inv_inv]; rfl
    have b2 : h0 * (g * y)⁻¹ * g = h0 * y⁻¹ := by group
    have b3 : a / dt (g * y) = a / dt g / dt y := by rw [detUnit_mul₃, div_div]
    have b4 : md (dt (g * y)).val ^ (((n : ℝ) + 1) / 2) = (md (dt g).val) ^ (((n : ℝ) + 1) / 2) * md (dt y).val ^ (((n : ℝ) + 1) / 2) := by
      rw [detUnit_mul₃, Units.val_mul, modulus_mul_eq₂, Real.mul_rpow hm.le (md_pos _).le]
    rw [b1, b2, b3, b4, ofReal_mul, ← b5]
    ring
  show GeneralLinearIntegral μ (fun x : GL (Fin n) 𝕜 => Ψ x.val * W (h0 * x * g) * kL (a * dt x) * ((md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) =
    GeneralLinearIntegral μ (fun z : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ z.val * W (h0 * z⁻¹ * g) * kR (a / dt z) * ((md (dt z).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ))
  rw [hL, glIntegral_const_mul₂, (higi 𝕜 μ hμ n FL g).2.1, hFL, key, hR, glIntegral_const_mul₂, (higi 𝕜 μ hμ n FR g).1, ← mul_assoc, a4, one_mul, hFR]

theorem main : ModulusCharacterKernelRules → ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → ArchimedeanRankinSelberg.SchwartzTranslateFourier → WhittakerTypeRightTranslate := by
  intro _ higi hftr 𝕜 _ _ _ μ hμ n c W g
  exact ⟨fun h => ⟨wt_tr c W g h, growth_condition_of_whittaker_type c W h⟩, fun kL kR h => functional_equation_translate μ hμ higi hftr W g kL kR h⟩

end GeneralLinearForms.Proofs₂.WhittakerTranslation
