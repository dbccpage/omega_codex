import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists
import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CyclotomicExtensions
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis

section
variable {k : Type} [Field k] [NumberField k]
def SU (S : Finset (Pl k)) (x : k) : Prop := x ≠ 0 ∧ ∀ v ∉ S, v.valuation k x = 1
def placeOrder₆ (v : Pl k) (x : k) : ℤ := -WithZero.log (v.valuation k x)
def cz (w : InfinitePlace k) (x : EE k) : ℂ :=
  if h : w.IsReal then (x.1 ⟨w, h⟩ : ℝ) else x.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩
def om (m : InfinitePlace k → ℕ) (x : EE k) : ℂ := ∏ w, (cz w x / ‖cz w x‖) ^ m w
def AtInf (m : InfinitePlace k → ℕ) (χ : (Ad k)ˣ →* ℂ) : Prop := ∀ a : (Ad k)ˣ, (∀ v, pv v a.val = 1) → χ a = om m (pinf a.val)
end

def SUnitsModPowersFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (N : ℕ), 0 < N → ∃ R : Finset k, (∀ ρ ∈ R, SU S ρ) ∧
  ∀ x, SU S x → ∃ ρ ∈ R, ∃ y, SU S y ∧ x = ρ * y ^ N
def PowerInExtensionOfPowerModAlmostAll : Prop := ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] (N : ℕ) (ζ : L) (x : k), 0 < N →
  IsPrimitiveRoot ζ N → (∀ᶠ v : Pl k in cofinite, ∃ a : k, v.valuation k (a ^ N - x) < 1) → ∃ y : L, y ^ N = algebraMap k L x
def St_real : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (N : ℕ) (x : k) (y : CyclotomicField N k), 0 < N → y ^ N = algebraMap k _ x → ∃ z : k, z ^ N = x ^ 2
def ChevalleySUnitCongruence : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (S : Finset (Pl k)) (N : ℕ), 0 < N → ∃ T : Finset (Pl k), Disjoint T S ∧ ∀ x, SU S x →
  (∀ v ∈ T, v.valuation k (x - 1) < 1) → IsSquare x ∧ ∃ z : k, z ^ N = x ^ 2
def UnitaryCharacterExtension₂ : Prop := ∀ (A : Type) [CommGroup A] (U V : Subgroup A) (f : U →* Circle), (∀ x : U, x.1 ∈ V → f x = 1) →
  ∃ g : A →* Circle, (∀ x : U, g x = f x) ∧ ∀ x ∈ V, g x = 1
def ExistsCharacterWithLocalComponents : Prop := ∀ (k : Type) [Field k] [NumberField k] (S T : Finset (Pl k)) (e : Pl k → ℂ) (m : InfinitePlace k → ℕ), Disjoint T S → (∀ v ∈ S, ‖e v‖ = 1) →
  (∀ x : k, SU S x → (∀ v ∈ T, v.valuation k (x - 1) < 1) → om m (mixedEmbedding k x) * ∏ v ∈ S, e v ^ placeOrder₆ v x = 1) →
  ∃ (χ : (Ad k)ˣ →* ℂ) (κ : Pl k → ℂ), IsChar χ ∧ AtInf m χ ∧ (∀ v ∉ T, IsUnramifiedWithValueAt χ v (κ v) ∧ ‖κ v‖ = 1) ∧ ∀ v ∈ S, κ v = e v
def IdeleClassCharacterIsCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] (χ : (Ad k)ˣ →* ℂ), IsChar χ → IsCuspForm (fun g : G k 1 => χ (GeneralLinearGroup.det g)) ∧
  ∀ v e, IsUnramifiedWithValueAt χ v e → Sat v (fun g : G k 1 => χ (GeneralLinearGroup.det g)) {e}
def St_unit : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (K : Type) [Field K] [NumberField K] [IsCMField K] [Algebra k K], Module.finrank k K = 2 →
  ∃ T : Finset (Pl K), ∀ x : K, SU ∅ x → (∀ v ∈ T, v.valuation K (x - 1) < 1) → ∃ y : k, x = algebraMap k K y ^ 2

end GeneralLinearForms.ConverseTheoremPreliminaries
