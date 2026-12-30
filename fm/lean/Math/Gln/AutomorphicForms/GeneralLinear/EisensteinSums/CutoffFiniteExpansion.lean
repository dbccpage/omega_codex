import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffDataExistence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def CutoffVectorFiniteExpansion : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (S : Finset (Pl k)) (r : ℕ) (ε : ℝ) (ν : Measure (GL (Fin (m + 1)) (EE k))) β κ a M₀ μ M U, ε ≤ 1 / 2 → ArchimedeanKernelData c r ε ν β κ a → UnipotentCutoffData c S M₀ 0 m μ M U →
  ∀ x : G k (m + 1), IsTrivialAtInfinityAndOn S x → {γ : RationalUnipotentCosets k m | eA c S a U (rat γ.out) ≠ 0 ∧ Dom (up m.le_succ (cO S (rat γ.out)) * x)}.Finite
def CutoffVectorFiniteExpansion₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (S : Finset (Pl k)) (r : ℕ) (ε : ℝ) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] β κ a M₀ μ M U C sh (F : G k (m + 1) → ℂ),
  c ≠ 0 → ε ≤ 1 / 2 → ArchimedeanKernelData c r ε ν β κ a → UnipotentCutoffData c S M₀ 0 m μ M U → IsFactoredAutomorphicOfLevel c S M₀ r C sh F → sh 1 = 1 → (∀ x, IsTrivialAtInfinityAndOn S x → sh x ≠ 0 → Dom x) →
  co c 0 (act μ (cvE ν κ F)) 1 = ∫ t, co c 0 F (jE t) * β t ∂ν ∧ ∀ x, IsTrivialAtInfinityAndOn S x →
    act μ (cvE ν κ F) x = (∫ t, co c 0 F (jE t) * β t ∂ν) * ∑' γ : RationalUnipotentCosets k m, eA c S a U (rat γ.out) * sh (up m.le_succ (cO S (rat γ.out)) * x)

end GeneralLinearForms.EisensteinSums
