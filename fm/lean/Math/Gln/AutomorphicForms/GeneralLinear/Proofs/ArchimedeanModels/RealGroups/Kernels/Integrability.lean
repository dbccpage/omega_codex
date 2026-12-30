import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SchurLemma
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.KernelDecay
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.WeightOrthogonality

open Filter Complex MeasureTheory Set
open scoped Topology Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.RadialKernelExistence
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_sh → ArchimedeanWhittakerIntegrals.St_pol → ArchimedeanModels.ExistsRadialKernelOfMellin := by
  intro hch hsh polarization_condition 𝕜 _ _ _ μ E hμ hE
  obtain ⟨c, hc, hp⟩ := polarization_condition 𝕜 μ hμ
  have hc0 : ((2 * π * c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π * c : ℝ) ≠ 0)
  set q : ℂ := ((2 * π * c : ℝ) : ℂ)⁻¹ with hq
  have hd : Differentiable ℂ fun s => q * E s := hE.1.const_mul q
  have hb : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖q * E s‖ ≤ C * Real.exp (-s.im ^ 2 / 2) := by
    intro a b
    obtain ⟨C, h⟩ := hE.2 a b
    refine ⟨‖q‖ * C, fun s h1 h2 => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h s h1 h2) (norm_nonneg _)
  obtain ⟨hk, hs⟩ := GeneralLinearForms.Proofs₂.MellinKernelDecay.mellin_kernel_integral_shift_line hch hsh 𝕜 0 (fun s => q * E s) hd hb
  have hw0 : wt 𝕜 0 = 0 := by simp [wt]
  obtain ⟨hmul, -, -, -, -, h1, -, -⟩ := hch 𝕜
  refine ⟨_, hk, fun w t hw => ?_, fun s => ?_⟩
  · have hm : md (w * t).val = md t.val := by
      rw [Units.val_mul, hmul]
      simp [md, hw]
    rw [h1 0 _ hw0, h1 0 _ hw0, hm]
  · have h := GeneralLinearForms.Proofs₂.ArchimedeanMellinTransform.core μ hch c (fun i F => (hp i F).1) (fun s => q * E s) hd hb _ 0 hk hs 0 s
    rw [h, sub_zero, if_pos hw0, hq, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

end GeneralLinearForms.Proofs₂.RadialKernelExistence
