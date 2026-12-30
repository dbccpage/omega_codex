import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound

def RealGammaQuotientDeterminesEntries : Prop := ∀ (R R' : Multiset CharacterEntry) (c b : ℂ), c ≠ 0 → (∀ x ∈ R + R', (x.1 = 0 ∨ x.1 = 1) ∧ |x.2.re| < 1 / 2) →
  (∀ s : ℂ, GaussianGammaProductRight ℝ R s * GaussianGammaProductLeft ℝ R' s = c * exp (b * s) * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductRight ℝ R' s)) → R = R'
def CMQuadraticCharacterExists : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ), IsSelfDualMeasure μ → IsSelfDualMeasure μ' → Module.finrank F K = 2 →
  (∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e) →
  ∃ (T : Finset (Pl F)) (η : Form F) (κ : Pl F → ℂ), IsOddCharacterWithParameters T η κ ∧ QuadLaw K κ T ∧ IsArchimedeanParameterList μ A η fun _ => [(1, 0)]

end GeneralLinearForms.ArchimedeanParameters
