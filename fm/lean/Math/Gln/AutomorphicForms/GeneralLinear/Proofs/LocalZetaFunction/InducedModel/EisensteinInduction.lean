import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.ParameterLists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaInductionStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums

theorem main : EisensteinSums.RightLineEisensteinSumExists → EisensteinSums.EisensteinSumMajorant → GLOneCharacterIsAutomorphic → EisensteinSeriesIsModel → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → GodementJacquet.St_ht → ModelExtendsByCharacters := by
  intro hlineX heisM haaT hmdS _ _ _ _ _ _ _ _ _ _ hht k _ _ _ _ v c S θ e ξ n₀ a β Φ₀ F₀ A hvS hUn hT hβ hAA₀ hM₀
  induction A with
  | zero =>
    refine ⟨Fin.elim0, Φ₀, F₀, ?_, ?_⟩
    · have : a + shiftedPowerSystem e n₀ (Fin.elim0 : Fin 0 → ℝ) = a := by funext u; simp [shiftedPowerSystem]
      rw [this]; exact hAA₀
    · simpa using hM₀
  | succ A ih =>
    obtain ⟨z, Φ, F, hAA, hM⟩ := ih
    have hL : (β ++ List.ofFn fun j => (((q v) ^ (-z j) : ℝ) : ℂ)).length = n₀ + A := by simp [hβ]
    obtain ⟨M, b₀, R₁, -, hR⟩ := stepM hlineX heisM haaT hmdS hht v c S θ e ξ hvS hUn hT (n₀ + A) _ _ hL Φ F hAA hM
    obtain ⟨h1, h2⟩ := hR R₁ le_rfl
    rw [system_step_eq_snoc] at h1
    rw [listSnoc] at h2
    exact ⟨Fin.snoc z (-(R₁ : ℝ)), _, _, h1, h2⟩

end GeneralLinearForms.Proofs₂.LocalZetaInductionStep
