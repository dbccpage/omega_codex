import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

def InducingSectionGodementJacquet : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (i l : ℕ) (S : Finset (Pl k)) M b₀ (Φ : G k i → ℂ) (Φ' : G k l → ℂ) β β' (z : ℂ),
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → EisensteinWhittakerCoefficientData 1 S M b₀ Φ Φ' → ∀ r : ℕ, GodementJacquet.HasModerateGrowthOfOrder r Φ → GodementJacquet.HasModerateGrowthOfOrder r Φ' → (∀ τ, GG volume (jA A τ) (β τ) Φ) → (∀ τ, GG volume (jA A τ) (β' τ) Φ') → SatisfiesConcatGodementJacquet A β β' z (sec S M b₀ Φ Φ' z)

end GeneralLinearForms.ArchimedeanConverse
