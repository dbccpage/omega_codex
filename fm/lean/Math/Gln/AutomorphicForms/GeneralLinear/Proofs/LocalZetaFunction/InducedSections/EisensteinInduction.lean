import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.ParameterLists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinInductionSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.LocalZetaInductionStep GeneralLinearForms.Proofs₂.LocalInducedModel

theorem main : EisensteinSums.RightLineEisensteinSumExists → EisensteinSums.EisensteinSumMajorant → St_aaC → ConstOneHasParameterOne → EisensteinKeepsFactorization → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → GodementJacquet.St_ht → GammaMultiplicativity.ExistsPaddedFormData := by
  intro hlineX heisM haaC haa1 hstepC _ _ _ _ _ _ _ _ _ _ hht k _ _ _ _ v m B c S f af hm hvS hUn hPar
  subst hm
  suffices h : ∃ (z' : Fin B → ℝ) (Ξ : G k (f.n + B) → ℂ) (w' : GL (Fin (f.n + B)) (v.adicCompletion k) → ℂ) (κ' : G k (f.n + B) → ℂ), AA c S (af + pw z') Ξ ∧ WhittakerFactorsAtPlace₂ v c Ξ w' κ' by
    obtain ⟨z', Ξ, w', κ', h1, h2⟩ := h
    exact ⟨z', Ξ, w', κ', ⟨rfl, hPar, h1, h2⟩⟩
  induction B with
  | zero =>
    obtain ⟨Ξ, w, κ, h1, h2⟩ := haaC k v c S f af hvS hUn hPar
    refine ⟨Fin.elim0, Ξ, w, κ, ?_, h2⟩
    have : af + pw (Fin.elim0 : Fin 0 → ℝ) = af := by funext u; simp [pw]
    rw [this]; exact h1
  | succ B ih =>
    obtain ⟨z, Ξ, w, κ, hAA, hFk⟩ := ih
    have hAA' := haa1 k c S
    obtain ⟨M, b₀, R₀, hE3, -, hR⟩ := hlineX k (f.n + B) 1 c S _ _ Ξ constOneGLOne ⟨v, hvS⟩ hUn hAA hAA'
    obtain ⟨r, hmg⟩ := hAA.mg
    obtain ⟨r', hmg'⟩ := hAA'.mg
    obtain ⟨R₀', hU⟩ := heisM k (f.n + B) 1 S M b₀ Ξ constOneGLOne (max r r') hE3.toSecD (moderateGrowth_mono hht (le_max_left _ _) hmg) (moderateGrowth_mono hht (le_max_right _ _) hmg') hAA.inv hAA'.inv
    obtain ⟨h1, V, rV, hVs, hVb⟩ := hR (max R₀ R₀') (le_max_left _ _)
    obtain ⟨U, r'', hUs, hUb⟩ := hU (max R₀ R₀') (le_max_right _ _)
    obtain ⟨w', κ', hFk'⟩ := hstepC k v (f.n + B) c S M b₀ Ξ ((max R₀ R₀' : ℕ) : ℂ) V rV w κ hUn.1 hvS hE3.toSecD hAA.inv hVs hVb ⟨U, r'', hUs, fun γ h => hUb γ h _ (by simp)⟩ hFk
    have e1 := system_step_eq_snoc (k := k) (fun _ _ => 1) 0 af z (max R₀ R₀')
    rw [powerSystem_one, powerSystem_one] at e1
    rw [e1] at h1
    exact ⟨Fin.snoc z (-((max R₀ R₀' : ℕ) : ℝ)), _, w', κ', h1, hFk'⟩

end GeneralLinearForms.Proofs₂.EisensteinInductionSections
