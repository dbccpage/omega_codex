import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.FactoredVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def St_cs : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (a : Sys k), Par f S a → ∃ (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsModulus₂ S M ∧ IsClosedInvariantFormSpace f M 𝒰 ∧ 𝒰 ≠ ⊥ ∧
  ∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (a u)
def St_cnt : Prop := ∀ (P Q : Multiset CharacterEntry) (s₁ : ℂ), (∀ x ∈ P, |x.2.re| < 1 / 2) → (∀ x ∈ Q, |x.2.re| < 1 / 2) → P.map (fun x => (x.1, -conj x.2)) = P → 1 / 2 ≤ s₁.re → s₁.re < 1 →
  ∃ L₁ X : List CharacterEntry, ((L₁ ++ X : List CharacterEntry) : Multiset CharacterEntry) = P ∧ 2 * X.length ≤ P.card ∧ ∀ β : List CharacterEntry, (β : Multiset CharacterEntry) = Q →
    GaussianGammaProductRight ℂ (ArchimedeanWhittaker.entrySums β X) s₁ ≠ 0 ∧ ((tR P Q).count (0, -s₁) : ℕ∞) ≤ analyticOrderAt (GaussianGammaProductLeft ℂ (ArchimedeanWhittaker.entrySums β X)) s₁

end GeneralLinearForms.ArchimedeanParameters
