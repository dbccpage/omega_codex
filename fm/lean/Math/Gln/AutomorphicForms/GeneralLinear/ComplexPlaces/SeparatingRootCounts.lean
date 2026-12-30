import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.ZetaIntegral
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UnitaryWeakLifts
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuadraticCharacter
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ComplexPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.SphericalZetaIntegral

def Fre {F : Type} [Field F] [NumberField F] (V : Finset (Pl F)) (fd : Pl F → ℕ) (c : Pl F → ℂ) : Prop := (∀ u, ‖c u‖ = 1) ∧ ∀ u ∈ V, ∀ u' ∈ V, u ≠ u' → ¬ IsOfFinOrder (c u ^ fd u' / c u' ^ fd u)

def SignedRootCountBalance : Prop := ∀ (I J : Type) (s : Finset I) (t : Finset J) (Q : ℝ) (f : I → ℕ) (f' : J → ℕ) (A P : I → Multiset ℂ) (A' : J → Multiset ℂ), 1 < Q → (∀ i ∈ s, 0 < f i ∧ (0 : ℂ) ∉ A i ∧ (0 : ℂ) ∉ P i) → (∀ j ∈ t, 0 < f' j ∧ (0 : ℂ) ∉ A' j) →
  (∀ z : ℂ, z ≠ 0 → ∑ i ∈ s, (((A i).count (z ^ f i) : ℤ) - (A i).count (z ^ f i / (Q ^ f i : ℝ)) - (P i).count (z ^ f i)) = ∑ j ∈ t, (((A' j).count (z ^ f' j) : ℤ) - (A' j).count (z ^ f' j / (Q ^ f' j : ℝ)))) →
  (∀ i ∈ s, P i = 0) ∧ (∀ z : ℂ, z ≠ 0 → ∑ i ∈ s, (A i).count (z ^ f i) = ∑ j ∈ t, (A' j).count (z ^ f' j)) ∧ ∑ i ∈ s, f i * (A i).card = ∑ j ∈ t, f' j * (A' j).card
def TwistsSeparatePlaces : Prop := ∀ (I : Type) (V : Finset I) (f : I → ℕ) (c : I → ℂ) (C : I → ℂ → ℤ) (𝒦 : Set ℕ), 𝒦.Infinite → (∀ u ∈ V, 0 < f u ∧ c u ≠ 0 ∧ {z | z ≠ 0 ∧ C u z ≠ 0}.Finite) →
  (∀ u ∈ V, ∀ u' ∈ V, u ≠ u' → ¬ IsOfFinOrder (c u ^ f u' / c u' ^ f u)) → (∀ k ∈ 𝒦, ∀ z : ℂ, z ≠ 0 → ∑ u ∈ V, C u (z ^ f u / c u ^ k) = 0) → ∀ u ∈ V, ∀ z : ℂ, z ≠ 0 → C u z = 0

def UnramifiedCharactersIndependent : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Finset (Pl k)) (fd : Pl k → ℕ), (∀ u ∈ V, 0 < fd u) → ∃ κ : Pl k → ℂ, Fre V fd κ ∧ ∀ N : ℕ, ∃ μ : Form k, ∀ v, Sat v μ.φ {κ v ^ N}

end GeneralLinearForms.ComplexPlaces
