import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.DiagonalSigns
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.SumOfTranslates

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum (uh_injective ex extend_adelicBlockEmbed blockCompactInvariant_extend oH_eq_peL)

theorem main : EigenvectorFromZeros.HeckePolynomialsAreTranslateSums → OperatorAsSumOfRightTranslates := by
  intro hpeR k _ _ m S u u' ϖ ϖ' p f f' P d _ hT
  obtain ⟨-, -, hne⟩ := hT.off
  obtain ⟨hϖ, hϖ'⟩ := hT.unif
  obtain ⟨μ, hμ, H⟩ := (hpeR k m u u' ϖ ϖ' hϖ hϖ' hne).2 P
  have bij : Set.BijOn (uh : G k m → G k (m + 1)) (uh ⁻¹' ↑μ.support) ↑μ.support :=
    ⟨fun x hx => hx, uh_injective.injOn, fun y hy => by obtain ⟨h, -, rfl⟩ := hμ y hy; exact ⟨h, hy, rfl⟩⟩
  have key : ∀ (Φ : G k (m + 1) → ℂ) g, act μ Φ g = (μ.comapDomain uh bij.injOn).sum fun y c => c * Φ (g * uh y) :=
    fun Φ g => (Finsupp.sum_comapDomain uh μ (fun y c => c * Φ (g * y)) bij).symm
  have sup : ∀ y ∈ (μ.comapDomain uh bij.injOn).support, IsTrivialOffPlaces {u, u'} y := fun y hy => by
    have : uh y ∈ μ.support := by rw [Finsupp.mem_support_iff] at hy ⊢; rwa [Finsupp.comapDomain_apply] at hy
    obtain ⟨h, hh, e⟩ := hμ _ this
    rwa [uh_injective e]
  refine ⟨μ.comapDomain uh bij.injOn, sup, fun F h1 h2 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := H _ (blockCompactInvariant_extend h1) (blockCompactInvariant_extend h2)
  refine ⟨fun h => ?_, fun x hx g => ?_, fun x hx g => ?_⟩
  · rw [oH_eq_peL, a3, key]
    exact Finsupp.sum_congr fun y _ => by rw [← map_mul, extend_adelicBlockEmbed]
  · rw [oH_eq_peL, oH_eq_peL, map_mul]; exact a1 x hx _
  · rw [oH_eq_peL, oH_eq_peL, map_mul]; exact a2 x hx _

end GeneralLinearForms.Proofs₂.SphericalAction
