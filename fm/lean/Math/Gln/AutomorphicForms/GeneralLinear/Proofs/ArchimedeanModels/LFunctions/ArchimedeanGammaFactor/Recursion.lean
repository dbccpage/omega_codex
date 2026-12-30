import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.MellinShift

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorRecursion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.MellinEntireBoundedInStrips → DeterminantOperatorFourierTransform → MellinZetaFunctionalEquation → CapelliZetaIntegralRecursion → MellinRatioRecursion := by
  intro hC hMb hfm hzz hcap 𝕜 _ _ _ μ n H _ j w l l' kL kR hμ hLG hw hL hR hFE hA hB
  obtain ⟨σ₁, h⟩ := far hC hfm hzz hcap μ j w l l' kL kR hμ hLG hw hL hR hFE hA hB
  rintro ⟨i, s⟩
  have dL : Differentiable ℂ fun s => UnitsMellinTransform μ kL (i, s) := (hMb 𝕜 μ hμ kL hL i).1
  have dR : Differentiable ℂ fun s => UnitsMellinTransform μ kR (i, s) := (hMb 𝕜 μ hμ kR hR i).1
  have sh : ∀ s : ℂ, ((i, s) : CharacterEntry) + (0, 2 / (dd 𝕜 : ℂ)) = (i, s + 2 / (dd 𝕜 : ℂ)) := fun s => by ext <;> simp
  have dL' : Differentiable ℂ fun s => UnitsMellinTransform μ kL ((i, s) + (0, 2 / (dd 𝕜 : ℂ))) := by
    simp only [sh]; exact dL.comp (differentiable_id.add_const _)
  have dR' : Differentiable ℂ fun s => UnitsMellinTransform μ kR ((i, s) + (0, 2 / (dd 𝕜 : ℂ))) := by
    simp only [sh]; exact dR.comp (differentiable_id.add_const _)
  have pA : Differentiable ℂ fun s : ℂ => (l.map (rA 𝕜 (i, s) + ·)).prod :=
    prod_diff l _ (by unfold rA; simp only []; fun_prop)
  have pB : Differentiable ℂ fun s : ℂ => (l'.map (rB 𝕜 ((i, s) + e1 𝕜) + ·)).prod :=
    prod_diff l' _ (by unfold rB e1; simp only [Prod.mk_add_mk]; fun_prop)
  exact congrFun (GeneralLinearForms.Proofs₂.ParameterGodementJacquet.id_left (((dL'.mul pA).mul pB).mul dR) (((differentiable_const _).mul dR').mul dL) σ₁ fun s hs => h (i, s) hs) s

end GeneralLinearForms.Proofs₂.GammaFactorRecursion
