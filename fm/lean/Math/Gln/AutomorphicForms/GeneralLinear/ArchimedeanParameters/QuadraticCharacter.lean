import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound

def QuadraticCMCharacterForm : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K], Module.finrank F K = 2 →
  ∃ (N : ℕ) (T : Finset (Pl F)) (T' : Finset (Pl K)) (η : Form F) (κ : Pl F → ℂ), DeepCharacters.IsPlacesOverModulus N T ∧ DeepCharacters.IsPlacesOverModulus N T' ∧ Over T T' ∧ η.n = 1 ∧ Par η T (SatakeSystemBackground.ch κ) ∧ QuadLaw K κ T ∧ ∀ v ∉ T, WhittakerExponentBound.ind K (SatakeSystemBackground.one : Sys K) v = {1, κ v}
def TotallyRealRankOneCharacter : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (η : Form F), η.n = 1 → ∃ x : (F →+* ℂ) → CharacterEntry, ∀ τ, ((x τ).1 = 0 ∨ (x τ).1 = 1) ∧ (x τ).2.re = 0 ∧
  InfAt (jA A τ) η.φ {(x τ).2} ∧ ∀ (t : GL (Fin η.n) ℝ) g, η.φ (g * jA A τ t) = ch (x τ) (dt t) * η.φ g
def TrivialFormParameterLists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), IsSelfDualMeasure μ →
  ∃ o : Form k, o.n = 1 ∧ (∀ u, Sat u o.φ {1}) ∧ IsArchimedeanParameterList μ A o fun _ => [(0, 0)]
def DegreeOneEulerProductNonzero : Prop := ∀ (k : Type) [Field k] [NumberField k] (T : Finset (Pl k)) (e : Pl k → ℂ) (H : ℂ → ℂ), (∀ v, ‖e v‖ ≤ 1) → IsEuler T (fun v => eulerFactorPolynomial {e v}) H → ∃ s, H s ≠ 0

end GeneralLinearForms.ArchimedeanParameters
