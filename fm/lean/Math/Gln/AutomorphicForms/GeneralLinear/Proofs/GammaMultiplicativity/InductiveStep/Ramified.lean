import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.RamifiedRowIdentity
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TorusTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductiveStepRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

open GeneralLinearForms.Proofs₂.VanishingCaseRamified (exists_level_localTwist localCharacter_inv_ne_zero)

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_cmp → LocalZetaFunction.St_ball → LocalZetaFunction.St_ser → AdelicAnalysis.St_bas → ReductionTheory.St_mat → LocalZetaFunction.St_chr → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.TruncatedZetaOperatorStability → LocalZetaFunction.St_conj → TranslatesPreserveLocalWhittaker → FirstRowFactorAnyCharacter → RamifiedStageStep := by
  intro _ hcm hball hser hb hm hchr _ hf hst hcj _ hrow k _ _ v μ _ ϖ t n i l h h' x F' c hL x0 hne ⟨t', t'0, hlev⟩ hu ht hS
  obtain ⟨ρ, hχ⟩ := hchr k v
  obtain ⟨g₀, hg₀⟩ : ∃ g, F' g ≠ 0 := Function.ne_iff.1 hne
  have key : ∀ η : CharactersOfLevelTrivialAt v ϖ t, ∃ c' : ℤ → ℂ, (∃ e₀ : ℤ, ∀ e < e₀, c' e = 0) ∧
      (∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧ ls (fun e => ((q v ^ ((e : ℝ) * ((l + 1 : ℕ) + 1) / 2) : ℝ) : ℂ) * c η e) =
        HahnSeries.single a C * characterInvGammaFactor v η x * ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * c' e) ∧
      ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) y, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v l R)) (NormalizedBlockRestriction v h' (auxiliaryLocalDatum₂ v η F') g) y = c' e * NormalizedBlockRestriction v h' (auxiliaryLocalDatum₂ v η F') g y := fun η => by
    obtain ⟨s, s0, hs⟩ := exists_level_localTwist (hb k) (hcm k n) η hL.2.1 t'0 hlev
    exact core hb hcm hf hst hcj hball hser μ hχ hL.1 h h' (characterInvGammaFactor_ne_zero η x) s0 hs (c η) (rowSeriesRelation_twist hrow hm μ hL h h' x x0 η hu ht (c η)) (hS η).2
      ⟨g₀, mul_ne_zero hg₀ (localCharacter_inv_ne_zero η _)⟩
  choose c' k1 k2 k3 using key
  refine ⟨c', fun η => ⟨k1 η, k3 η⟩, fun η => ?_⟩
  obtain ⟨C, a, C0, hE⟩ := k2 η
  refine ⟨C, a, C0, ?_⟩
  push_cast at hE
  exact hE

end GeneralLinearForms.Proofs₂.InductiveStepRamified
