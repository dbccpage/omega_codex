import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.MeanOnSpan
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFactorization
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneIrreducibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LevelMeanOnSpan

theorem main : AdelicAnalysis.St_bas → ClassClosedUnderSpan → St_cau → St_pi → St_eM → LevelIffLocalLevel → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → MirabolicExpansion.St_co1 → AdelicAnalysis.AllIdeleLogNormProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → St_irr := by
  intro _ hclsp hcau hpi heM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ _ _ v f φ M hCl hM1 hSmp ψ hψ hψ0
  by_contra hn
  have hClψ := hclsp k f φ ψ {v} hCl hψ hψ0
  obtain ⟨ω, hω, hAu⟩ := hcau k f φ {v} hCl
  have hle : spn {v} ψ ≤ spn {v} φ := translateSpan_le_of_mem {v} φ ψ hψ
  have hφs : φ ∈ spn {v} φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  obtain ⟨p1, p2, -, -⟩ := matrixCoefficient_one_sesquilinear hpi f.pos ω hω (spn {v} φ) hAu
  have h0 : ∀ b ∈ spn {v} ψ, TranslatedInnerProduct φ b 1 = 0 := by
    intro b hb
    obtain ⟨b', hb', hP⟩ := heM k v f ψ M ω hClψ hM1 b hb
    have hb0 : b' = 0 := by
      by_contra hne
      exact hn (translateSpan_le_of_mem {v} ψ b' hb'.1 (hSmp.2 b' ⟨hle hb'.1, hb'.2⟩ hne))
    rw [hP φ (hAu φ hφs) (hAu b (hle hb)) hω hSmp.1, hb0]
    simp [TranslatedInnerProduct, per]
  have h1 : ∀ a ∈ spn {v} φ, TranslatedInnerProduct a ψ 1 = 0 := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ => TranslatedInnerProduct a ψ 1 = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨y, hy, rfl⟩
      have hyi : IsTrivialOffPlaces {v} y⁻¹ := ⟨by rw [map_inv, hy.1, inv_one], fun u hu => by rw [map_inv, hy.2 u hu, inv_one]⟩
      have hb : (fun g => ψ (g * y⁻¹)) ∈ spn {v} ψ := Submodule.subset_span ⟨y⁻¹, hyi, rfl⟩
      have := (hpi k f.n ω φ φ (fun g => ψ (g * y⁻¹)) f.pos hω (hAu φ hφs) (hAu φ hφs) (hAu _ (hle hb))).2.2.2.2.2 y 1
      simp only [mul_one, mul_inv_cancel, mul_inv_cancel_right] at this
      rw [this]; exact h0 _ hb
    · simp [TranslatedInnerProduct, per]
    · intro a a' ha ha' e e'
      rw [p1 a a' ψ ha ha' hψ, e, e', add_zero]
    · intro c a ha e
      rw [p2 c a ψ ha hψ, e, mul_zero]
  exact hψ0 ((hpi k f.n ω ψ ψ ψ f.pos hω (hAu ψ hψ) (hAu ψ hψ) (hAu ψ hψ)).2.2.2.2.1 (h1 ψ hψ))

end GeneralLinearForms.Proofs₂.MultiplicityOneIrreducibility
