import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.EigenvectorApproximation
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.PrimeDegreeExtensions
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.QuadraticSymbol
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.UnramifiedAdditiveCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

def hsn {A : Type} [Ring A] (e : ℕ → A) (m : ℕ) : ℕ → ℕ → A
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => ∑ i ∈ Finset.range (j + 1), hs e m i * hsn e m n (j - i)

def CompleteSymmetricPowerSeries : Prop := ∀ (m n : ℕ) (β : Multiset ℂ), β.card = m → ∃ C : ℝ, (∀ j, ‖hsn (fun i => β.esymm i) m n j‖ ≤ C ^ j) ∧
  ∀ X : ℂ, ‖X‖ * C < 1 → (∑' j, hsn (fun i => β.esymm i) m n j * X ^ j) * eulerFactorPolynomial β X ^ n = 1

end GeneralLinearForms.SphericalZetaIntegral
