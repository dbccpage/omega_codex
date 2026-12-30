import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.Main
import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelBoundFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → LocalZetaFunction.St_chr → LocalZetaFunction.St_ball → LocalZetaFunction.TruncatedZetaOperatorStability → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.LocalTransformsPreserveTestFunctions → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → LocalZetaFunction.GlobalFunctionalEquationSimpleVector → LocalZetaFunction.ZerosPolesFromFunctionalEquations → LocalZetaFunction.CongruenceIndicatorIsTestFunction → LocalZetaFunction.St_shift → LocalZetaFunction.TranslatesPreserveClass → LocalLevelBound.LocalFunctionalEquationAtLevel := by
  intro _ hq1 hchr hball hstR hlevj hloc2 hcau hpi hgjA hana hik hshift hemS k _ _ _ _ v μ _ f c φ S₀ M Pg Qg hClφ hMd hLevφ hltv hSmp hG hRg
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨hIKT, hIKB, V, hV, hIo⟩ := hik k v f.n μ (pv v M.val) ht0 hltv
  obtain ⟨-, c₁, c₂, hc₁, hc₂, hF0, hF1⟩ := hloc2 k v f.n μ (pv v M.val) ρ hρ ht0 hltv
  have K : ∀ ψ ∈ LevelPartOfTranslateSpan v M φ, ψ ≠ 0 → _ := fun ψ hψ hψ0 =>
    core hq1 hball hstR hlevj hcau hpi hgjA hana hshift v μ f c ψ S₀ M ρ V c₁ c₂ hρ (hemS k v f φ ψ M hClφ hLevφ hSmp hψ hψ0).1 hMd (hemS k v f φ ψ M hClφ hLevφ hSmp hψ hψ0).2.1 hltv
      (hemS k v f φ ψ M hClφ hLevφ hSmp hψ hψ0).2.2.1 hG hIKT hIKB hV (fun e g => hIo (G k f.n) (finitePlaceEmbedding v) ψ ((hlevj k v f.n M ψ).1 hψ.2) e g) hc₁ hc₂ hF0 hF1 Pg Qg hRg
  have hq : 1 < q v := by have := (hq1 k).1 v; linarith
  refine ⟨((c₂ * V : ℝ) : ℂ), by exact_mod_cast (mul_pos hc₂ hV).ne', ?_⟩
  intro ψ hψ Ψ hΨ hΨB P Q P' Q' hR hR' X hX
  by_cases hψ0 : ψ = 0
  · subst hψ0
    have z : ∀ Ψ' : Mx f.n (v.adicCompletion k) → ℂ, tc v μ Ψ' (0 : G k f.n → ℂ) = fun _ => 0 := by
      intro Ψ'; funext e; simp [tc, TranslatedInnerProduct, per]
    rw [z] at hR hR'
    rw [numerator_eq_zero_of_rationalRepresentation_zero hq hR, numerator_eq_zero_of_rationalRepresentation_zero hq hR']; simp
  · exact (K ψ hψ hψ0).2 Ψ hΨ hΨB P Q P' Q' hR hR' X hX

end GeneralLinearForms.Proofs₂.LevelBoundFunctionalEquation
