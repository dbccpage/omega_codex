import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.WeightOrthogonality

open Filter Complex MeasureTheory Set
open scoped Topology Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanMellinTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : ModulusCharacterKernelRules → GammaFactorsEntireGaussianDecay → FactorKernelDecayContourShift → St_pol → KernelMellinTransforms := by
  intro hch heb hkd polarization_condition 𝕜 _ _ _ μ hμ
  obtain ⟨c, hc, hp⟩ := polarization_condition 𝕜 μ hμ
  refine ⟨((2 * π * c : ℝ) : ℂ), ?_, fun i j s => ?_⟩
  · exact_mod_cast (by positivity : (2 * π * c : ℝ) ≠ 0)
  obtain ⟨dL, dR, hb⟩ := heb 𝕜 {(i, 0)}
  have hb' := hb (by simp)
  obtain ⟨kL, kR, hs⟩ := hkd 𝕜 i
  constructor
  · exact core μ hch c (fun i F => (hp i F).1) _ dL
      (fun a b => (hb' a b).imp fun C h s h1 h2 => (h s h1 h2).1) _ i kL (fun σ t => (hs σ t).1) j s
  · exact core μ hch c (fun i F => (hp i F).1) _ dR
      (fun a b => (hb' a b).imp fun C h s h1 h2 => (h s h1 h2).2) _ i kR (fun σ t => (hs σ t).2) j s

end GeneralLinearForms.Proofs₂.ArchimedeanMellinTransform
