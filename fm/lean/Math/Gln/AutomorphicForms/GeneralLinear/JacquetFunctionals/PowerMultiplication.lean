import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerUniqueness

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def MultiplicationByCoordinatePower : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (M : List CharacterEntry) (A : ℕ), ∀ G ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) (sh1 M n (-(A : ℤ) • tau 𝕜)), (fun g => vv 0 g ^ A * G g) ∈ NormalisedPrincipalSeries (n := n + 1) M ∧
  (∀ x, res (fun g => vv 0 g ^ A * G g) x = res G x) ∧ (0 < A → ∀ g, vv 0 g = 0 → vv 0 g ^ A * G g = 0)

end GeneralLinearForms.JacquetFunctionals
