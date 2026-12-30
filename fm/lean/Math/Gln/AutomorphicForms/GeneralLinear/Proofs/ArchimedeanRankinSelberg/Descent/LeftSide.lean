import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.LeftConvergence

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ArchimedeanWhittakerIntegrals.FactorKernelDecayContourShift → ArchimedeanWhittakerIntegrals.TateWeakFunctionalEquation → ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanWhittakerIntegrals.WeakEquationConvolution → ArchimedeanWhittakerIntegrals.St_z1 → OpenCellBlockIdentities → GroupIntegralOpenCellFormula → DescentLeftSideIntegral := by
  intro hch hhu hcv hkd htk hgi hfc hz1 hcalg higc 𝕜 _ _ _ μ hμ l x i kL kR F hkL hkR hLG hhi hbl α ρ η Θ Ψ a₀ hα1 hα2 hα3 hη1 hη2 hDT a g
  obtain ⟨-, -, -, -, -, -, -, kd⟩ := hch 𝕜
  obtain ⟨kaLd, kaRd, -⟩ := hkd 𝕜 (i + x.1)
  have K1 : IsRapidDecayAtZeroAndInfinity (cvU μ (fun t => leftFactorKernel (i + x.1) t / ch x t) kL) := (hcv 𝕜 μ hμ.1 _ _ ((kd _ kaLd).2.1 x) hkL).2.1
  set K := cvU μ (fun t => leftFactorKernel (i + x.1) t / ch x t) kL with hK
  have dbl : ∀ (m₁ : GL (Fin 1) 𝕜) (m₂ : GL (Fin l) 𝕜), dt (bl m₁ m₂) = dt m₁ * dt m₂ := fun m₁ m₂ => ((hcalg 𝕜 1 l 0 0).2 m₁ m₂).2.2.1
  have dlo : ∀ v : Fin l → Fin 1 → 𝕜, dt (lo v) = 1 := fun v => ((hcalg 𝕜 1 l 0 v).2 1 1).2.2.2.1
  have dhi : ∀ u : Fin 1 → Fin l → 𝕜, dt (hi u) = 1 := fun u => ((hcalg 𝕜 1 l u 0).2 1 1).2.2.2.2
  let G : GL (Fin (1 + l)) 𝕜 → ℂ := fun y => F (y * g) * K (a * dt y) * ((md (dt y).val ^ ((((1 + l : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)
  have hG : ∀ u y, G (hi u * y) = G y := fun u y => by
    show F (hi u * y * g) * K (a * dt (hi u * y)) * _ = F (y * g) * K (a * dt y) * _
    rw [mul_assoc (hi u), hhi, detUnit_mul₂, dhi, one_mul]
  have s1 : sL μ K (fun y => F (y * g)) a Ψ = GeneralLinearIntegral μ fun y => Ψ y.val * G y := by
    unfold sL
    congr 1; funext y
    show _ = Ψ y.val * (F (y * g) * K (a * dt y) * _)
    ring
  have hc : IGc μ fun y => Ψ y.val * G y := by
    obtain ⟨σ, -, -, -, h⟩ := hgi 𝕜 μ hμ.1 (1 + l) _ (MonoidHom.id _) (fun y => F (y * g))
      (lg_mul_right F hLG _ continuous_id (fun _ _ _ h => h) g) ((((1 + l : ℕ) : ℝ) - 1) / 2) Ψ 1
    have h2 := (h (fun t => K (a * t)) ((kd _ K1).2.2.1 a)).1
    have e : (fun y => Ψ y.val * G y) = fun y : GL (Fin (1 + l)) 𝕜 => Ψ y.val * (fun y => F (y * g)) (1 * MonoidHom.id _ y) * (fun t => K (a * t)) (dt y) *
        ((md (dt y).val ^ ((((1 + l : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ) := by
      funext y
      show Ψ y.val * (F (y * g) * K (a * dt y) * _) = Ψ y.val * F (1 * y * g) * K (a * dt y) * _
      rw [one_mul]; ring
    rw [e]; exact h2
  rw [s1, (higc 𝕜 μ hμ.1 1 l Ψ G hG).1 hc, ← integral_const_mul]
  congr 1; funext v
  have pt : ∀ (m₁ : GL (Fin 1) 𝕜) (m₂ : GL (Fin l) 𝕜), (∫ u, Ψ (cL m₁.val u v m₂.val) ∂muM μ 1 l) * G (bl m₁ m₂ * lo v) * (((md (dt m₁).val)⁻¹ ^ l : ℝ) : ℂ) =
      (η v * (∫ u, ρ u ∂muM μ 1 l) * (a₀ m₁.val * ch x (dt m₁))) *
        (Θ m₂.val * F (bl 1 m₂ * lo v * g) * ((md (dt m₂).val ^ ((l : ℝ) / 2) : ℝ) : ℂ) * K (a * dt m₁ * dt m₂)) := by
    intro m₁ m₂
    have e := congrArg (fun r : ℝ => (r : ℂ)) (pw1 _ _ (md_pos (dt m₁).ne_zero) (md_pos (dt m₂).ne_zero) l)
    simp only [ofReal_mul] at e
    have e2 : mp m₁.val.det ((l : ℂ) / 2) = ((md (dt m₁).val ^ ((l : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← mp_eq _ (dt m₁).ne_zero, det_val_eq_dt_val]; push_cast; rfl
    have e3 : F (bl m₁ m₂ * lo v * g) = ch x (dt m₁) * mp m₁.val.det ((l : ℂ) / 2) * F (bl 1 m₂ * lo v * g) := by
      rw [blockDiag_eq_mul, mul_assoc (bl m₁ 1), mul_assoc (bl m₁ 1), hbl]
    show _ * (F (bl m₁ m₂ * lo v * g) * K (a * dt (bl m₁ m₂ * lo v)) * ((md (dt (bl m₁ m₂ * lo v)).val ^ ((((1 + l : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)) * _ = _
    rw [(hDT.le v m₁.val m₂.val).2, e3, e2, detUnit_mul₂, dlo, mul_one, dbl, Units.val_mul, modulus_mul_distrib, ← mul_assoc a]
    linear_combination (η v * (∫ u, ρ u ∂muM μ 1 l) * a₀ m₁.val * Θ m₂.val * ch x (dt m₁) * F (bl 1 m₂ * lo v * g) * K (a * dt m₁ * dt m₂)) * e
  simp only [pt, glIntegral_const_mul]
  have co := core hch hhu hcv hkd htk hfc hz1 μ hμ l x (i + x.1) kL hkL α a₀ hDT.tr hα1.continuous hα2 hα3
    (fun h => Θ h.val * F (bl 1 h * lo v * g) * ((md (dt h).val ^ ((l : ℝ) / 2) : ℝ) : ℂ))
    (fun M => by simpa only [mul_assoc (bl 1 _) (lo v) g] using hP hgi μ hμ.1 F hLG (lo v * g) Θ M) a
  simp only [sL_eq]
  rw [← co, ← glIntegral_const_mul, ← glIntegral_const_mul]
  congr 1; funext m
  ring

end GeneralLinearForms.Proofs₂.DescentLeftSide
