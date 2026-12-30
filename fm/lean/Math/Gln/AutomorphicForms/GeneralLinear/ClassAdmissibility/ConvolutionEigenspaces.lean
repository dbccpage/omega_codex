import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ClassInnerProduct
import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.RankinSelbergGivenVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ClassAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.ForcedZeros GeneralLinearForms.MirabolicExpansion
def ExistsCommutingConvolutionKernel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (m : ℕ), ∀ U ∈ 𝓝 (1 : G k m), ∃ M α, IsModulus₂ Set.univ M ∧ KernelsHeckeCharacters.Ker M α ∧ Function.support α ⊆ U ∧
  ∀ (ν : G k m →₀ ℂ) (F : G k m → ℂ), (∀ h ∈ ν.support, glInfiniteComponent h = 1) → Continuous F → Lev Set.univ M F → Lev Set.univ M (act ν F) → cv α (act ν F) = act ν (cv α F)
def ConvolutionEigenspaceExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) η (S : Set (Pl k)) (a : Sys k) M (α : G k m → ℝ) (w₀ : AdelicBoundedContinuous k m), 0 < m → IsChar η → (∀ x, η (zr k x) = 1) → (∀ v ∉ S, (a v).card = m) → IsModulus₂ S M → KernelsHeckeCharacters.Ker M α →
  In η S a w₀ → Lev Set.univ M w₀ → cv α (cv α (cv α w₀)) ≠ 0 → ∃ (c : ℂ) (E : Submodule ℂ (AdelicBoundedContinuous k m)), c ≠ 0 ∧ FiniteDimensional ℂ E ∧ E ≠ ⊥ ∧
    ∀ w : AdelicBoundedContinuous k m, w ∈ E ↔ In η S a w ∧ Lev Set.univ M w ∧ cv α w = c • ⇑w
def ClassVectorFiniteLevelSpan : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ (S : Finset (Pl k)) M, InCuspidalClass f φ → ∃ e₀ M', InCuspidalClass f e₀ ∧ (∀ F : G k f.n → ℂ, Lev S M F → Lev S M' F) ∧ Lev S M' φ ∧
  FiniteDimensional ℂ (Submodule.span ℂ {ψ | ψ ∈ spn S e₀ ∧ Lev S M' ψ})
def OrthogonalTranslatesConsequence : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ ψ, InCuspidalClass f φ → InCuspidalClass f ψ → (∀ x, ip (fun g => φ (g * x)) ψ = 0) → ∃ (S : Finset (Pl k)) (v : Pl k) (η : (Ad k)ˣ →* ℂ) (A : Sys k) (M₁ D : (Ad k)ˣ)
  (t' : Fin f.n → (Ad k)ˣ) (φ₁ ψ₁ : AdelicBoundedContinuous k f.n), v ∉ S ∧ IsChar η ∧ IsModulus₂ S M₁ ∧ IsDif D ∧ ‖pv v D.val‖ = 1 ∧ Base 1 D S t' ∧ Base 1 D (insert v S : Finset (Pl k)) t' ∧ (∀ i : Fin f.n, i.val + 1 = f.n → t' i = 1) ∧
    In η S A φ₁ ∧ In η S A ψ₁ ∧ Lev Set.univ M₁ φ₁ ∧ Lev Set.univ M₁ ψ₁ ∧ IsSmoothVector₃ φ₁ ∧ co 1 0 φ₁ (dg t') ≠ 0 ∧ co 1 0 ψ₁ (dg t') ≠ 0 ∧ (∀ u ∉ S, (A u).prod ≠ 0) ∧ satakeSystemTheory.Cusp S A ∧
    ∀ x, ip (fun g => φ₁ (g * x)) ψ₁ = 0
def OrthogonalTranslatesRankinSelbergData : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ ψ, InCuspidalClass f φ → InCuspidalClass f ψ → (∀ x, ip (fun g => φ (g * x)) ψ = 0) → ∃ (d : GivenVectorRankinSelbergData k f.n f.n) (η' : (Ad k)ˣ →* ℂ) (φ' : AdelicBoundedContinuous k f.n) (C₀ : GL (Fin f.n) (d.v.adicCompletion k) → ℂ), d.Ok ∧ d.IsSecondCuspidalVector η' (cj d.A) φ' ∧
  d.IntegrandFactorsAtPlace (co (-1) 0 φ') C₀ ∧ LocalMeanTorusSeriesCondition d.v 0 C₀ (eulerFactorPolynomial (ten (d.A d.v) (cj d.A d.v))) ∧ satakeSystemTheory.Cusp d.S d.A ∧ ∀ w ∈ d.V, ∀ y, per 0 (fun g => w (g * y) * φ' g) = 0

end GeneralLinearForms.ClassAdmissibility
