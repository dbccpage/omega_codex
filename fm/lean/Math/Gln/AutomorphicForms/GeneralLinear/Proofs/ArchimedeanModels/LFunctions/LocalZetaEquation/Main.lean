import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.LocalZetaEquation.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.LocalZetaEquation.KernelFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.LocalZetaEquation.FourierSchwartz

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.St_sc → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → MellinZetaFunctionalEquation := by
  intro hch hhu _ hcv 𝕜 _ _ _ μ n H _ j w hμ hLG
  obtain ⟨r, hr⟩ := hLG
  refine ⟨(n : ℝ) + ((n + 1) * r : ℕ) + 2, fun kL kR hkL hkR hFE Ψ x g hcase => ?_⟩
  have := hμ
  obtain ⟨hbs, ν, hνH, hν⟩ := hhu 𝕜 μ hμ
  obtain ⟨hWc, B, hB⟩ := hr g
  obtain ⟨Ψ', hΨ'⟩ := fmS μ Ψ
  have hΨ'e : (Ψ' : Mx n 𝕜 → ℂ) = MatrixFourierTransform₂ μ Ψ := funext hΨ'
  obtain ⟨-, -, -, hchx, -, -, -, hKD⟩ := hch 𝕜
  have hmul : ∀ t u : 𝕜ˣ, ch x (t * u) = ch x t * ch x u := fun t u => ((hchx x).2.2 t u).1
  have hne : ∀ t : 𝕜ˣ, ch x t ≠ 0 := fun t => ((hchx x).2.2 t 1).2.1
  have hinv : ∀ t : 𝕜ˣ, ch x t⁻¹ = (ch x t)⁻¹ := fun t => ((hchx x).2.2 t 1).2.2.1
  have hn : ∀ t : 𝕜ˣ, ‖ch x t‖ = md t.val ^ x.2.re := fun t => ((hchx x).2.2 t 1).2.2.2.2.1
  have hcc : Continuous (ch x : 𝕜ˣ → ℂ) := (hchx x).1
  have hIU : ∀ κ : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity κ → IUc μ fun a => κ a / ch x a := fun κ hκ =>
    (hcv 𝕜 μ hμ _ _ ((hKD κ hκ).2.1 x) ((hKD κ hκ).2.1 x)).1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hig : ∀ (Θ : 𝓢(Mx n 𝕜, ℂ)) (W χ : GL (Fin n) 𝕜 → ℂ), Continuous W → Continuous χ →
      (∀ y, ‖W y‖ ≤ B * (n ! : ℝ) ^ r * (pp y * (1 + (md (dt y).val)⁻¹)) ^ ((n + 1) * r)) → ∀ e : ℝ,
      (∀ y, ‖χ y‖ = md (dt y).val ^ e) → (Cpt Θ ∨ (n : ℝ) + ((n + 1) * r : ℕ) + 1 ≤ e) →
      IGc μ (fun y => Θ y.val * W y * χ y) := by
    intro Θ W χ hW hχ hb e hχn h
    rcases h with h | h
    · exact igC μ Θ h W χ hW hχ _ _ hb e hχn
    · exact igS μ Θ W χ hW hχ _ _ hb e h hχn
  have hdet : Continuous fun y : Mx n 𝕜 => (of y).det :=
    (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) 𝕜 => y.det)
  have hPL : IGc μ fun y => (Ψ y.val * w (g * j y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) * ch x (dt y) := by
    have h := hig Ψ (fun y => w (g * j y))
      (fun y => ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ch x (dt y)) hWc
      ((cmr _).mul (hcc.comp continuous_detUnit₄)) (fun y => (norm_translate_le_and_norm_translate_inv_le j w r g B hB y).1) (((n : ℝ) - 1) / 2 + x.2.re)
      (fun y => by
        rw [norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (m_pos y).le _),
          ← Real.rpow_add (m_pos y)])
      (by
        rcases hcase with h | h
        · exact Or.inl h.1
        · right; linarith [h.2])
    have e : (fun y : GL (Fin n) 𝕜 => (Ψ y.val * w (g * j y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) * ch x (dt y))
        = fun y => Ψ y.val * w (g * j y) * (((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ch x (dt y)) := by
      funext y; ring
    rw [e]; exact h
  have hPR : IGc μ fun y => (Ψ' y.val * w (g * j y⁻¹) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) * ch x (dt y)⁻¹ := by
    have h := hig Ψ' (fun y => w (g * j y⁻¹))
      (fun y => ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * ch x (dt y)⁻¹) (hWc.comp continuous_inv)
      ((cmr _).mul (hcc.comp continuous_detUnit₄.inv)) (fun y => (norm_translate_le_and_norm_translate_inv_le j w r g B hB y).2) (((n : ℝ) + 1) / 2 + -x.2.re)
      (fun y => by
        rw [norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (m_pos y).le _),
          m_inv', Real.inv_rpow (m_pos y).le, ← Real.rpow_neg (m_pos y).le, ← Real.rpow_add (m_pos y)])
      (by
        rcases hcase with h | h
        · right; linarith [h.2]
        · left; rw [hΨ'e]; exact h.1)
    have e : (fun y : GL (Fin n) 𝕜 => (Ψ' y.val * w (g * j y⁻¹) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) * ch x (dt y)⁻¹)
        = fun y => Ψ' y.val * w (g * j y⁻¹) * (((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * ch x (dt y)⁻¹) := by
      funext y; ring
    rw [e]; exact h
  have fL := fubini_kernel_torus_group μ ν hν (fun y => Ψ y.val * w (g * j y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ))
    dt (fun y => (of y).det) hdet.measurable (fun y h => rfl) kL (ch x) hmul hne hPL (hIU kL hkL)
  have fR := fubini_kernel_torus_group μ ν hν (fun y => Ψ' y.val * w (g * j y⁻¹) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ))
    (fun y => (dt y)⁻¹) (fun y => ((of y).det)⁻¹) hdet.measurable.inv
    (fun y h => by rw [Units.val_inv_eq_inv_val]; rfl) kR (ch x) hmul hne hPR (hIU kR hkR)
  have hmid : (fun a : 𝕜ˣ => GeneralLinearIntegral μ (fun y => Ψ y.val * w (g * j y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * kL (a * dt y)) / ch x a)
      = fun a : 𝕜ˣ => GeneralLinearIntegral μ (fun y => Ψ' y.val * w (g * j y⁻¹) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * kR (a * (dt y)⁻¹)) / ch x a := by
    funext a
    congr 1
    have h := hFE a Ψ g
    calc _ = GeneralLinearIntegral μ (fun x => Ψ x.val * w (g * j x) * kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) := by
          congr 1; funext y; ring
      _ = _ := h
      _ = _ := by
          congr 1; funext y
          have hy : Ψ' y.val = MatrixFourierTransform₂ μ Ψ y.val := hΨ' _
          rw [hy, div_eq_mul_inv]; ring
  rw [hmid, fR] at fL
  have eL : GodementJacquetIntegralLeft μ j w Ψ x g = GeneralLinearIntegral μ fun y => (Ψ y.val * w (g * j y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) * ch x (dt y) := by
    unfold GodementJacquetIntegralLeft; congr 1; funext y; ring
  have eR : GodementJacquetIntegralRight μ j w (MatrixFourierTransform₂ μ Ψ) x g = GeneralLinearIntegral μ fun y => (Ψ' y.val * w (g * j y⁻¹) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) * ch x (dt y)⁻¹ := by
    unfold GodementJacquetIntegralRight; congr 1; funext y
    have hy : Ψ' y.val = MatrixFourierTransform₂ μ Ψ y.val := hΨ' _
    rw [hy, hinv]; ring
  rw [eL, eR]
  exact fL.symm

end GeneralLinearForms.Proofs₂.LocalZetaEquation
