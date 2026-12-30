import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.FourierTransformRelation
import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.RelationUniqueness
import Gln.AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace
import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.BadPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.CayleyRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.WeakTransferTowers

def St_sets : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (Bk : Finset (Pl k)) (BK : Finset (Pl K)), ∃ (M₀ : ℕ) (T : Finset (Pl k)) (T' : Finset (Pl K)),
  DeepCharacters.IsPlacesOverModulus M₀ T ∧ DeepCharacters.IsPlacesOverModulus M₀ T' ∧ Over T T' ∧ Bk ⊆ T ∧ BK ⊆ T'
def EulerProductFunctionsFarRight : Prop := ∀ (k : Type) [Field k] [NumberField k] (T : Finset (Pl k)) (a : Sys k) (e : Pl k → ℂ) (n : ℕ), (∀ u ∉ T, (a u).card ≤ n ∧ ‖e u‖ = 1 ∧ ∀ z ∈ a u, ‖z‖ ≤ q u ∧ ‖z⁻¹‖ ≤ q u) →
  ∃ H H' : ℂ → ℂ, ∀ s : ℂ, 2 < s.re → GammaMultiplicativity.LR T a e s (H s) ∧ H s ≠ 0 ∧ GammaMultiplicativity.LR T (GammaMultiplicativity.iv a) (fun u => (e u)⁻¹) s (H' s) ∧ H' s ≠ 0

end GeneralLinearForms.CayleyRelation
