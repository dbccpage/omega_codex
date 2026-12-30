import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Complex MeasureTheory SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateIntegralGammaFactor
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem z_smul {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) (a : ℂ) (g : 𝕜 → ℂ) (x : CharacterEntry) :
    Z1 μ (fun y => a * g y) x = a * Z1 μ g x := by
  unfold Z1 UnitsIntegral
  rw [← integral_const_mul]
  congr 1
  funext t
  by_cases h : t = 0
  · simp [h]
  · simp only [h, dite_false]; ring

theorem main : GaussianIsSchwartz → WeightedGaussianFourier → GaussianTateIntegral → St_t2 → St_t1 := by
  intro hsw hgf hgz ht2 𝕜 _ _ _ μ hμ Φ x h0 h1
  obtain ⟨Φ', hΦ'⟩ := hsw 𝕜 x.1
  obtain ⟨c, hc, hz⟩ := hgz 𝕜 μ hμ.1
  have e := ht2 𝕜 μ hμ Φ Φ' x h0 h1
  have e1 : (Φ' : 𝕜 → ℂ) = gau x.1 := funext hΦ'
  have e2 : F1 μ (gau x.1 : 𝕜 → ℂ) = fun y => I ^ wt 𝕜 x.1 * gau (-x.1) y := funext fun y => hgf 𝕜 μ hμ x.1 y
  rw [e1, e2, z_smul] at e
  have z1 := hz x.1 x.2 h0
  have z2 := hz (-x.1) (1 - x.2) (by simp; linarith)
  have hI : I ^ (-(wt 𝕜 x.1 : ℤ)) * I ^ wt 𝕜 x.1 = 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_mul_cancel₀ (pow_ne_zero _ I_ne_zero)
  have hx : x = (x.1, x.2) := rfl
  unfold iR
  apply mul_right_cancel₀ hc
  set A := Z1 μ Φ x
  set B := Z1 μ (F1 μ Φ) (-x.1, 1 - x.2)
  have z1' : Z1 μ (gau x.1) x * iL 𝕜 x = c := z1
  linear_combination (I ^ (-(wt 𝕜 x.1 : ℤ)) * iL 𝕜 x * iL 𝕜 (-x.1, 1 - x.2)) * e - A * iL 𝕜 x * z2
    + B * I ^ (-(wt 𝕜 x.1 : ℤ)) * iL 𝕜 (-x.1, 1 - x.2) * z1'
    - A * iL 𝕜 x * iL 𝕜 (-x.1, 1 - x.2) * Z1 μ (gau (-x.1)) (-x.1, 1 - x.2) * hI

end GeneralLinearForms.Proofs₂.TateIntegralGammaFactor
