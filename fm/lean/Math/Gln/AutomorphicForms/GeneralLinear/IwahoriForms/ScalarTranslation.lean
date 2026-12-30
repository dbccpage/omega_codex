import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ConjugationDuality
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ResidueField
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

def ScalarTranslationCentralCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (φ : G k n → ℂ) (η : (Ad k)ˣ →* ℂ), (∀ z g, φ (blockScalarDiagonal n z * g) = η z * φ g) → ∀ x y, φ (y * finitePlaceEmbedding v (blockScalarDiagonal n x)) = cu η v x * φ y

end GeneralLinearForms.IwahoriForms
