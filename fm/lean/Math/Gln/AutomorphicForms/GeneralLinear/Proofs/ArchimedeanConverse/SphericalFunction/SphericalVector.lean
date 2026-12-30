import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.OrthogonalVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.SphericalEigenvector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseSphericalVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.SphericalHeckeEigenvector

theorem main : EigenvectorFromZeros.AdelicBasicFactsHold → WhittakerRays.LevelVectorsFiniteDimensional → WhittakerRays.LevelAnnihilatorDependsOnClass → SymmetricFunctions.St_cos → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.CommutingJointEigenvector → LocalZetaFunction.LevelIffLocalLevel → EigenvectorFromZeros.DoubleCosetFiniteUnion → EigenvectorFromZeros.HeckeGeneratorCommutesWithAll → EigenvectorFromZeros.FixedVectorInSphericalHeckeSpan → EigenvectorFromZeros.SphericalFormNonzeroSatake → SphericalSatakeParametersAgree := by
  intro K _ adm2 _ hcm _ _ levj H hcmG avK eigK k _ _ _ _ u f
  by_cases hex : ∃ φ, InCuspidalClass f φ ∧ ∀ x ∈ KO u f.n, ∀ g, φ (g * finitePlaceEmbedding u x) = φ g
  · obtain ⟨φ, hCl, hFx⟩ := hex
    obtain ⟨β, hS, h0⟩ := eigK k u f φ hCl hFx
    refine ⟨β, h0, fun ψ hψ hFψ => ⟨hS.1, hFψ, fun ϖ hϖ i hi g => ?_⟩⟩
    have he : hk H u (blockScalarDiagonal i ϖ) φ = ((√(q u) : ℂ) ^ (i * (f.n - i)) * β.esymm i) • φ := by
      rw [hk_eq]; funext g; exact hS.2.2 ϖ hϖ i hi g
    have := adm2 k u f φ ψ 1 (mu H u (blockScalarDiagonal i ϖ) ((√(q u) : ℂ) ^ (i * (f.n - i)) * β.esymm i)) hCl hψ (mu_on K.cmp H u _ _)
      (fun F hF => by
        rw [lev_iff K levj] at hF ⊢
        rw [act_mu, hk_eq]
        exact (FxS u).sub_mem (hcm k f.n u ϖ i F hϖ hi hF).1 ((FxS u).smul_mem _ hF))
      (fun φ' h h' => by
        rw [act_mu]
        exact kill H hcmG avK u hϖ hi hFx he h ((lev_iff K levj u φ').1 h'))
      ((lev_iff K levj u ψ).2 hFψ)
    rw [act_mu, hk_eq] at this
    exact congrFun (sub_eq_zero.1 this) g
  · exact ⟨0, by simp, fun φ h1 h2 => absurd ⟨φ, h1, h2⟩ hex⟩

end GeneralLinearForms.Proofs₂.ConverseSphericalVector
