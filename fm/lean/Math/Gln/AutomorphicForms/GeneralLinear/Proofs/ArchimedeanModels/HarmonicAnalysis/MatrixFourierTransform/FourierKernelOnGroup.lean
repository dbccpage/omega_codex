import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CommutingPlaces

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GeneralLinearIntegralSubtraction
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SatakeSystemBackground

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem IG_sub_of_IGc [MeasurableSpace 𝕜] (μ : Measure 𝕜) (A B : GL (Fin n) 𝕜 → ℂ) (hA : IGc μ A) (hB : IGc μ B) : GeneralLinearIntegral μ (fun x => A x - B x) = GeneralLinearIntegral μ A - GeneralLinearIntegral μ B := by
  unfold GeneralLinearIntegral
  unfold IGc at hA hB
  rw [← integral_sub hA hB]
  congr 1; funext x
  simp only [ex0]
  split_ifs <;> ring

theorem modulus_inv_rpow (t : 𝕜ˣ) (r : ℝ) : md (t⁻¹).val ^ r = md t.val ^ (-r) := by
  have h : md (t⁻¹).val = (md t.val)⁻¹ := by simp [md]
  have h0 : 0 ≤ md t.val := by unfold md; positivity
  rw [h, Real.inv_rpow h0, Real.rpow_neg h0]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → ArchimedeanWhittakerIntegrals.St_gi → GroupIntegralInversionInvariant → St_fkG := by
  intro hch hfm hgi hig 𝕜 _ _ _ μ n H _ j kL kR w hSD hL hR hw
  obtain ⟨-, -, -, -, -, -, -, hKD⟩ := hch 𝕜
  have key : ∀ (a : 𝕜ˣ) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : H), ArchimedeanModels.Rb μ j (FunctionalEquationKernelDifference μ kL kR a Ψ) w g =
      GeneralLinearIntegral μ (fun x => Ψ x.val * w (g * j x) * kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) -
        GeneralLinearIntegral μ fun y => MatrixFourierTransform₂ μ Ψ y.val * w (g * j y⁻¹) * kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) := by
    intro a Ψ g
    obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ hSD n Ψ
    obtain ⟨-, -, -, -, h1⟩ := hgi 𝕜 μ hSD.1 n H j w hw (((n : ℝ) - 1) / 2) Ψ g
    obtain ⟨-, -, -, -, h2⟩ := hgi 𝕜 μ hSD.1 n H j w hw (((n : ℝ) + 1) / 2) Ψ' g
    have hA := (h1 (fun t => kL (a * t)) ((hKD kL hL).2.2.1 a)).1
    have hB' : IGc μ fun y => MatrixFourierTransform₂ μ Ψ y.val * w (g * j y⁻¹) * kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) := by
      have := (h2 (fun t => kR (a * t)) ((hKD kR hR).2.2.1 a)).2
      have e : (fun y : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ y.val * w (g * j y⁻¹) * kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) =
          fun x => Ψ' x.val * w (g * j x⁻¹) * kR (a * (dt x)⁻¹) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) := by
        funext y; rw [← hΨ' y.val, div_eq_mul_inv]
      rw [e]; exact this
    have hi := hig 𝕜 μ n (fun y => MatrixFourierTransform₂ μ Ψ y.val * w (g * j y⁻¹) * kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) hSD.1
    rw [← hi.1, ← IG_sub_of_IGc μ _ _ hA (hi.2.2 hB')]
    unfold ArchimedeanModels.Rb
    congr 1; funext x
    have e1 : dt x⁻¹ = (dt x)⁻¹ := map_inv _ x
    simp only [FunctionalEquationKernelDifference, inv_inv, e1, div_inv_eq_mul, modulus_inv_rpow]
    rw [show -(((n : ℝ) + 1) / 2) = -((n : ℝ) + 1) / 2 by ring]
    ring
  constructor
  · intro h a Ψ g
    rw [key, h a Ψ g, sub_self]
  · intro h a Ψ g
    exact sub_eq_zero.1 ((key a Ψ g).symm.trans (h a Ψ g))

end GeneralLinearForms.Proofs₂.GeneralLinearIntegralSubtraction
