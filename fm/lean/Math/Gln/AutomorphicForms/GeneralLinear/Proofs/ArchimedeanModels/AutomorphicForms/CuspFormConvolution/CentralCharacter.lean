import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.InnerProductTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.CuspConvolutionCentralCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → AdelicAnalysis.CharacterWeakApproximation → ReductionTheory.St_sl → ReductionTheory.St_right → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → InvariantSpaceUnitaryCentralCharacter := by
  intro _ _ _ _ _ hchar _ _ _ _ wa _ _ _ _ k _ _ _ _ f M 𝒰 hU
  obtain ⟨ηf, f1, -, f3⟩ := (hchar k).1 f
  have same : ∀ χ : G k f.n → ℂ, InCuspidalClass f χ → ∀ z g, χ (blockScalarDiagonal f.n z * g) = ηf z * χ g := fun χ hχ => by
    obtain ⟨hc, hs, -⟩ := hχ
    obtain ⟨η, h1, h2, h3⟩ := (hchar k).1 ⟨f.n, f.pos, χ, hc⟩
    have : η = ηf := GeneralLinearForms.Proofs₂.InnerProductTranslation.char_eq wa h1 f1 (by
      filter_upwards [hs] with v ⟨a, a1, a2⟩
      exact ⟨a.prod, (h3 v a a2).2, (h3 v a a2).1, (f3 v a a1).1⟩)
    rw [← this]; exact h2
  refine ⟨ηf, f1.abs, fun v hv => ⟨⟨v.continuous, ‖v‖, v.norm_coe_le_norm⟩, ?_, ?_⟩⟩
  · rcases (hU.2 v hv).1 with h | h
    · subst h; intro _ _ _; rfl
    · exact cl_inv h
  · rcases (hU.2 v hv).1 with h | h
    · subst h; intro _ _; simp
    · exact same _ h

end GeneralLinearForms.Proofs₂.CuspConvolutionCentralCharacter
