import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

def BumpMeansNonzero : Prop := ∀ (n : ℕ) (W : GL (Fin n) ℝ → ℂ) (ε : ℝ), Continuous W → W 1 ≠ 0 → 0 < ε → ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∀ b : GL (Fin n) ℝ → ℝ, Measurable b → (∀ x, 0 ≤ b x) →
  (∀ x, b x ≠ 0 → ∀ i j, ‖(x.val - 1) i j‖ ≤ ε') → IGc volume (fun x => (b x : ℂ)) → GeneralLinearIntegral volume (fun x => (b x : ℂ)) = 1 → GeneralLinearIntegral volume (fun x => W x * b x) ≠ 0
def HaarIntegralInverseTransposeInvariant : Prop := ∀ (n : ℕ) (F : GL (Fin n) ℝ → ℂ), GeneralLinearIntegral volume (fun x => F (transposeInverse₃ x)) = GeneralLinearIntegral volume F ∧ (IGc volume (fun x => F (transposeInverse₃ x)) ↔ IGc volume F)

def FactorisableVectorRealTranslate : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (S : Finset (Pl k)) M a β κ w (Θ : G k (m + 1) → ℂ) τ (x₀ : GL (Fin (m + 1)) ℝ),
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → IsFactorisableAutomorphic A S M a β κ w Θ → IsFactorisableAutomorphic A S M a β κ (Function.update w τ fun g => w τ (g * x₀)) fun g => Θ (g * jA A τ x₀)
def FactorisableVectorCutoff : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (S : Finset (Pl k)) M a β κ w (Θ : G k (m + 1) → ℂ) τ (ε : ℝ),
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → IsFactorisableAutomorphic A S M a β κ w Θ → w τ 1 ≠ 0 → 0 < ε → ∃ (W' : GL (Fin (m + 1)) ℝ → ℂ) (Θ' : G k (m + 1) → ℂ) (a₁ : GL (Fin m) ℝ → ℂ) (c : ℂ),
    IsFactorisableAutomorphic A S M a β κ (Function.update w τ W') Θ' ∧ Cta ε a₁ ∧ c ≠ 0 ∧ ∀ h, W' (up m.le_succ h) = c * a₁ h
def FactorisableVectorDualCutoff : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (S : Finset (Pl k)) M a β κ w (Θ : G k (m + 1) → ℂ) τ (ε : ℝ),
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → IsFactorisableAutomorphic A S M a β κ w Θ → dl (w τ) 1 ≠ 0 → 0 < ε → ∃ (W' : GL (Fin (m + 1)) ℝ → ℂ) (Θ' : G k (m + 1) → ℂ) (a₁ : GL (Fin m) ℝ → ℂ) (c : ℂ),
    IsFactorisableAutomorphic A S M a β κ (Function.update w τ W') Θ' ∧ Cta ε a₁ ∧ c ≠ 0 ∧ ∀ h, dl W' (up m.le_succ h) = c * conj (a₁ h)

end GeneralLinearForms.ArchimedeanConverse
