import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.LeftConvergence

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation GeneralLinearForms.Proofs₂.DescentLeftSide
variable {𝕜 : Type} [RCLike 𝕜]

lemma detUnit_inv₂ {n : ℕ} (p : GL (Fin n) 𝕜) : dt p⁻¹ = (dt p)⁻¹ := by simp [dt]

lemma pwR (y z : ℝ) (hy : 0 < y) (hz : 0 < z) (l : ℕ) :
    (y⁻¹) ^ ((l : ℝ) / 2) * (y * z) ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) * (z⁻¹) ^ 1 = y * ((z⁻¹) ^ ((1 : ℝ) / 2) * z ^ (((l : ℝ) + 1) / 2)) := by
  have h1 : (y⁻¹) ^ ((l : ℝ) / 2) * y ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) = y := by
    rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]
    conv_rhs => rw [← Real.rpow_one y]
    congr 1; push_cast; ring
  have h2 : z ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) * (z⁻¹) ^ 1 = (z⁻¹) ^ ((1 : ℝ) / 2) * z ^ (((l : ℝ) + 1) / 2) := by
    rw [pow_one, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, ← Real.rpow_neg_one, ← Real.rpow_add hz, ← Real.rpow_add hz]
    congr 1; push_cast; ring
  rw [Real.mul_rpow hy.le hz.le]
  calc _ = ((y⁻¹) ^ ((l : ℝ) / 2) * y ^ ((((1 + l : ℕ) : ℝ) + 1) / 2)) * (z ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) * (z⁻¹) ^ 1) := by ring
    _ = _ := by rw [h1, h2]

lemma modulusPow_det_inv {n : ℕ} (m : GL (Fin n) 𝕜) (s : ℝ) : mp m⁻¹.val.det (s : ℂ) = (((md (dt m).val)⁻¹ ^ s : ℝ) : ℂ) := by
  rw [det_val_eq_dt_val, detUnit_inv₂, mp_eq _ (dt m)⁻¹.ne_zero, Units.val_inv_eq_inv_val, modulus_inv₃]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ArchimedeanWhittakerIntegrals.FactorKernelDecayContourShift → ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → OpenCellBlockIdentities → GroupIntegralOpenCellFormula → DescentRightSideIntegral := by
  intro hch hhu hcv hkd hgi hfm hcalg higc 𝕜 _ _ _ μ hμ l x i kL kR F hkL hkR hLG hhi hbl α ρ η Θ Ψ a₀ hα1 hα2 hα3 hη1 hη2 hDT a g
  have := hμ.1
  obtain ⟨-, -, -, chr, -, -, -, kd⟩ := hch 𝕜
  obtain ⟨kaLd, kaRd, -⟩ := hkd 𝕜 (i + x.1)
  have cv := hcv 𝕜 μ hμ.1 _ _ ((kd _ kaLd).2.1 x) hkR
  have K1 : IsRapidDecayAtZeroAndInfinity (cvU μ (fun t => leftFactorKernel (i + x.1) t / ch x t) kR) := cv.2.1
  rw [← cv.2.2.1]
  set K := cvU μ (fun t => leftFactorKernel (i + x.1) t / ch x t) kR with hK
  have dbl : ∀ (m₁ : GL (Fin 1) 𝕜) (m₂ : GL (Fin l) 𝕜), dt (bl m₁ m₂) = dt m₁ * dt m₂ := fun m₁ m₂ => ((hcalg 𝕜 1 l 0 0).2 m₁ m₂).2.2.1
  have dlo : ∀ v : Fin l → Fin 1 → 𝕜, dt (lo v) = 1 := fun v => ((hcalg 𝕜 1 l 0 v).2 1 1).2.2.2.1
  have dhi : ∀ u : Fin 1 → Fin l → 𝕜, dt (hi u) = 1 := fun u => ((hcalg 𝕜 1 l u 0).2 1 1).2.2.2.2
  obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ hμ (1 + l) Ψ
  let G : GL (Fin (1 + l)) 𝕜 → ℂ := fun y => F (y * g) * K (a * dt y) * ((md (dt y)⁻¹.val ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ)
  have hG : ∀ u y, G (hi u * y) = G y := fun u y => by
    show F (hi u * y * g) * K (a * dt (hi u * y)) * ((md (dt (hi u * y))⁻¹.val ^ _ : ℝ) : ℂ) = F (y * g) * K (a * dt y) * _
    rw [mul_assoc (hi u), hhi, detUnit_mul₂, dhi, one_mul]
  have s1 : sR μ K (fun y => F (y * g)) a Ψ = GeneralLinearIntegral μ fun y => MatrixFourierTransform₂ μ Ψ y.val * G y⁻¹ := by
    unfold sR
    congr 1; funext y
    show _ = MatrixFourierTransform₂ μ Ψ y.val * (F (y⁻¹ * g) * K (a * dt y⁻¹) * ((md (dt y⁻¹)⁻¹.val ^ _ : ℝ) : ℂ))
    rw [detUnit_inv₂, inv_inv, div_eq_mul_inv]
    ring
  have hc : IGc μ fun y => MatrixFourierTransform₂ μ Ψ y.val * G y⁻¹ := by
    obtain ⟨σ, -, -, -, h⟩ := hgi 𝕜 μ hμ.1 (1 + l) _ (MonoidHom.id _) (fun y => F (y * g))
      (lg_mul_right F hLG _ continuous_id (fun _ _ _ h => h) g) ((((1 + l : ℕ) : ℝ) + 1) / 2) Ψ' 1
    have h2 := (h (fun t => K (a * t)) ((kd _ K1).2.2.1 a)).2
    have e : (fun y => MatrixFourierTransform₂ μ Ψ y.val * G y⁻¹) = fun y : GL (Fin (1 + l)) 𝕜 => Ψ' y.val * (fun y => F (y * g)) (1 * MonoidHom.id _ y⁻¹) * (fun t => K (a * t)) (dt y)⁻¹ *
        ((md (dt y).val ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) := by
      funext y
      show MatrixFourierTransform₂ μ Ψ y.val * (F (y⁻¹ * g) * K (a * dt y⁻¹) * ((md (dt y⁻¹)⁻¹.val ^ _ : ℝ) : ℂ)) = Ψ' y.val * F (1 * y⁻¹ * g) * K (a * (dt y)⁻¹) * _
      rw [one_mul, detUnit_inv₂, inv_inv, show Ψ' y.val = MatrixFourierTransform₂ μ Ψ y.val from hΨ' _]; ring
    rw [e]; exact h2
  rw [s1, (higc 𝕜 μ hμ.1 1 l (MatrixFourierTransform₂ μ Ψ) G hG).2 hc, ← integral_const_mul]
  congr 1; funext v
  have pt : ∀ (m₁ : GL (Fin 1) 𝕜) (m₂ : GL (Fin l) 𝕜), (∫ u, MatrixFourierTransform₂ μ Ψ (cR m₁.val u v m₂.val) ∂muM μ 1 l) * G (bl m₁⁻¹ m₂⁻¹ * lo v) * (((md (dt m₂).val)⁻¹ ^ 1 : ℝ) : ℂ) =
      (η v * (∫ u, ρ u ∂muM μ 1 l) * (α (dt m₁).val * md (dt m₁).val / ch x (dt m₁))) *
        (MatrixFourierTransform₂ μ Θ m₂.val * (F (bl 1 m₂⁻¹ * lo v * g) * mp m₂⁻¹.val.det (1 / 2)) * K (a / dt m₁ / dt m₂) * ((md (dt m₂).val ^ (((l : ℝ) + 1) / 2) : ℝ) : ℂ)) := by
    intro m₁ m₂
    have e := congrArg (fun r : ℝ => (r : ℂ)) (pwR _ _ (md_pos (dt m₁).ne_zero) (md_pos (dt m₂).ne_zero) l)
    simp only [ofReal_mul] at e
    have e2 : mp m₁⁻¹.val.det ((l : ℂ) / 2) = (((md (dt m₁).val)⁻¹ ^ ((l : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← modulusPow_det_inv]; push_cast; rfl
    have e4 : mp m₂⁻¹.val.det (1 / 2) = (((md (dt m₂).val)⁻¹ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← modulusPow_det_inv]; push_cast; rfl
    have e3 : F (bl m₁⁻¹ m₂⁻¹ * lo v * g) = ch x (dt m₁⁻¹) * mp m₁⁻¹.val.det ((l : ℂ) / 2) * F (bl 1 m₂⁻¹ * lo v * g) := by
      rw [blockDiag_eq_mul, mul_assoc (bl m₁⁻¹ 1), mul_assoc (bl m₁⁻¹ 1), hbl]
    have e5 : dt (bl m₁⁻¹ m₂⁻¹ * lo v) = (dt m₁ * dt m₂)⁻¹ := by
      rw [detUnit_mul₂, dlo, mul_one, dbl, detUnit_inv₂, detUnit_inv₂, mul_inv]
    have e6 : a * (dt m₁ * dt m₂)⁻¹ = a / dt m₁ / dt m₂ := by rw [div_div, div_eq_mul_inv]
    have e7 : (m₁.val : Mx 1 𝕜) 0 0 = (dt m₁).val := (TateRankOneMatrixForm.detUnit_fin_one_val m₁).symm
    show _ * (F (bl m₁⁻¹ m₂⁻¹ * lo v * g) * K (a * dt (bl m₁⁻¹ m₂⁻¹ * lo v)) * ((md (dt (bl m₁⁻¹ m₂⁻¹ * lo v))⁻¹.val ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ)) * _ = _
    rw [(hDT.ri v m₁.val m₂.val).2, e3, e2, e4, e5, e6, e7, inv_inv, Units.val_mul, modulus_mul_distrib, detUnit_inv₂, ((chr x).2.2 (dt m₁) 1).2.2.1]
    linear_combination (η v * (∫ u, ρ u ∂muM μ 1 l) * α (dt m₁).val * MatrixFourierTransform₂ μ Θ m₂.val * (ch x (dt m₁))⁻¹ * F (bl 1 m₂⁻¹ * lo v * g) * K (a / dt m₁ / dt m₂)) * e
  simp only [pt, glIntegral_const_mul]
  rw [← IU_const_mul, ← IU_const_mul]
  refine TateRankOneMatrixForm.glIntegral_fin_one_eq_unitsIntegral μ _ _ fun m => ?_
  simp only [sR, dF]
  ring

end GeneralLinearForms.Proofs₂.DescentRightSide
