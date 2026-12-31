import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.PrescribedWhittakerWeight
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.EisensteinSums
def IntegrableKernelConvolution : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n r : ℕ) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] (κ : GL (Fin n) (EE k) → ℂ), 0 < n → Measurable κ →
  ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤ → ∃ K₀ : ℝ, ∀ (F : G k n → ℂ) (C : ℝ), Continuous F → (∀ g, ‖F g‖ ≤ C * hh g ^ r) →
  Continuous (cvE ν κ F) ∧ (∀ g, ‖cvE ν κ F g‖ ≤ K₀ * C * hh g ^ r) ∧
  (∀ j, IsInvariantRationalUnipotentFromRow j F → IsInvariantRationalUnipotentFromRow j (cvE ν κ F)) ∧ (∀ M, Lev Set.univ M F → Lev Set.univ M (cvE ν κ F)) ∧ (∀ v a, Sat v F a → Sat v (cvE ν κ F) a) ∧
  (∀ (t : (Ad k)ˣ) (w : ℂ), (∀ g, F (blockScalarDiagonal n t * g) = w * F g) → ∀ g, cvE ν κ F (blockScalarDiagonal n t * g) = w * cvE ν κ F g) ∧ ∀ (c : k) p g, co c p (cvE ν κ F) g = ∫ x, co c p F (g * jE x) * κ x ∂ν

end GeneralLinearForms.EigenvectorFromZeros
