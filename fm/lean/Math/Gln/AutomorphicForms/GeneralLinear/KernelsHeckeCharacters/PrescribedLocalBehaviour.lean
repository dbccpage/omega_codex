import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.LocalCharactersTwists
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetEquation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.KernelsHeckeCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity

def ChevalleyCongruencePrime : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (N : ℕ), N.Prime → ∃ T : Finset (Pl k), Disjoint T S ∧ ∀ x, SU S x → (∀ u ∈ T, u.valuation k (x - 1) < 1) → ∀ u, (N : ℤ) ∣ placeOrder₆ u x
def St_ch0 : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (S : Finset (Pl k)) (N : ℕ) (ζ : ℂ), N.Prime → ζ ^ N = 1 → v ∈ S → ∃ (T : Finset (Pl k)) (χ : (Ad k)ˣ →* ℂ) (κ : Pl k → ℂ),
  Disjoint T S ∧ IsChar χ ∧ AtInf 0 χ ∧ (∀ u ∉ T, IsUnramifiedWithValueAt χ u (κ u)) ∧ κ v = ζ ∧ ∀ u ∈ S.erase v, κ u = 1
def HeckeCharacterLocalComponentFiniteOrder : Prop := ∀ (k : Type) [Field k] [NumberField k] (χ : (Ad k)ˣ →* ℂ), IsChar χ → ∀ l : Pl k, (∃ t : l.adicCompletion k, t ≠ 0 ∧ ∀ x : (l.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ l x = 1) ∧
  ∃ d : ℕ, 0 < d ∧ ∀ x : (l.adicCompletion k)ˣ, ‖x.val‖ = 1 → cu χ l x ^ d = 1

end GeneralLinearForms.KernelsHeckeCharacters
