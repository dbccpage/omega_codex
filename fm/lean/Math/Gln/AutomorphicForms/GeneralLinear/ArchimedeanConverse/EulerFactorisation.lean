import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerProducts
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SmoothingProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

def RankinSelbergEulerFactorisation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (S : Finset (Pl k)) (H : G k n → ℂ) (E : Pl k → ℂ) (L : ℂ), Measurable H → IsInvariantUnipotentTrivialColumns 0 H →
  Integrable H (qm k n 0) → (∀ v ∉ S, ∃ (ϖ : (v.adicCompletion k)ˣ) (c : (Fin n → ℤ) → ℂ), Unif v ϖ ∧ (∀ g (l : Fin n → ℤ), NK v g → H (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = c l * H g) ∧
    ∀ L, HasSum (fun l => c l * (q v : ℂ) ^ twoRhoPairing l) L → L * E v = 1) → HasProd (fun v : {v // v ∉ S} => (E v)⁻¹) L →
  ∫ g, H g ∂qm k n 0 = L * ∫ g in {g | ∀ v ∉ S, NK v g}, H g ∂qm k n 0

def EulerProductConvergesRightHalfPlane : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (c : Sys k) (N : ℕ) (C : ℝ), (∀ u ∉ S, (c u).card ≤ N ∧ ∀ z ∈ c u, ‖z‖ ≤ q u ^ C) →
  ∃ σ : ℝ, (∀ s : ℂ, σ < s.re → Multipliable fun u : {u // u ∉ S} => (eulerFactorPolynomial (c u) (qs u.1 s))⁻¹) ∧
    ContinuousOn (fun s : ℂ => ∏' u : {u // u ∉ S}, (eulerFactorPolynomial (c u) (qs u.1 s))⁻¹) {s | σ < s.re}

def RankinSelbergUnramifiedComputation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : ℤ) (S : Finset (Pl k)) (a : Sys k) (sh : G k (m + 1) → ℂ) (v : G k m → ℂ), 0 < m → (c = 1 ∨ c = -1) →
  IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff c S a sh → Continuous v → IsInvariantRationalUnipotentFromRow m v → (∃ g, co ((-c : ℤ) : k) 0 v g ≠ 0) → ∀ u ∉ S, ∀ b : Multiset ℂ, Sat u v b → (0 : ℂ) ∉ b →
  ∃ (ϖ : (u.adicCompletion k)ˣ) (c0 : (Fin m → ℤ) → ℂ), Unif u ϖ ∧
    (∀ g (l : Fin m → ℤ), NK u g → sh (up m.le_succ (finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g)) * co ((-c : ℤ) : k) 0 v (finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g) = c0 l * (sh (up m.le_succ g) * co ((-c : ℤ) : k) 0 v g)) ∧
    ∀ s L : ℂ, HasSum (fun l : Fin m → ℤ => c0 l * exp ((s - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ l j) : G k m)) * (q u : ℂ) ^ twoRhoPairing l) L → L * eulerFactorPolynomial (ten (a u) b) (qs u s) = 1

def DualWhittakerType : Prop := ∀ (n : ℕ) (c : ℝ) (W : GL (Fin n) ℝ → ℂ), (IsWhittakerTypeWithGauges c W → IsWhittakerTypeWithGauges (-c) (dl W)) ∧ (IsWhittakerModerateUnderCentre c W → IsWhittakerModerateUnderCentre (-c) (dl W))

def SatakeParameterCrudeBound : Prop := ∀ n : ℕ, ∃ c : ℝ, ∀ (k : Type) [Field k] [NumberField k] (f : Form k) v a, f.n = n → Sat v f.φ a → ∀ z ∈ a, ‖z‖ ≤ q v ^ c ∧ ‖z⁻¹‖ ≤ q v ^ c

def LevelOfDualFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (M : (Ad k)ˣ) (v : G k n → ℂ), Lev Set.univ M v → Lev Set.univ M (v ∘ transposeInverse₃)

end GeneralLinearForms.ArchimedeanConverse
