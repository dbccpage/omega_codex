import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

def MatrixPoissonSummationNonsingular : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (Φ : (Fin (n * n) → Ad k) → ℂ) (g h : G k n), Continuous Φ → HasCompactSupport Φ →
  (∀ x : Matrix (Fin n) (Fin n) (Ad k), x.det = 0 → Φ (vec x) = 0 ∧ ft Φ (vec x) = 0) →
  Summable (fun γ : GL (Fin n) k => ‖ft Φ (vec (g⁻¹ * rat γ * h).valᵀ)‖) → ∑' γ : GL (Fin n) k, Φ (vec (h⁻¹ * rat γ * g).val) =
    exp (n * (lnd h - lnd g)) * ∑' γ : GL (Fin n) k, ft Φ (vec (g⁻¹ * rat γ * h).valᵀ)
def St_P1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M a (φ : G k n → ℂ) χ (Φ : (Fin (n * n) → Ad k) → ℂ) (ρ : ℝ → ℂ), 0 < n → Vec S M a φ → IsChar χ →
  Continuous Φ → HasCompactSupport Φ → (∀ x : Matrix (Fin n) (Fin n) (Ad k), x.det = 0 → Φ (vec x) = 0 ∧ ft Φ (vec x) = 0) →
  Measurable ρ → Integrable (fun y : G k n => Φ (vec y.val) * ρ (lnd y)) Measure.haar →
  Integrable (fun y : G k n => ft Φ (vec y.valᵀ) * (ρ (-lnd y) * exp (n * lnd y))) Measure.haar →
  ∫ y, Φ (vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * ρ (lnd y) ∂Measure.haar =
    ∫ y, ft Φ (vec y.valᵀ) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * (ρ (-lnd y) * exp (n * lnd y)) ∂Measure.haar
def GodementJacquetContinuationNonsingular : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M a (φ : G k n → ℂ) χ (Φ : (Fin (n * n) → Ad k) → ℂ) (σ₀ : ℝ), 0 < n → Vec S M a φ → IsChar χ → Continuous Φ → HasCompactSupport Φ →
  (∀ x : Matrix (Fin n) (Fin n) (Ad k), x.det = 0 → Φ (vec x) = 0 ∧ ft Φ (vec x) = 0) →
  (∀ σ ≥ σ₀, Integrable (fun y : G k n => Φ (vec y.val) * exp (σ * lnd y)) Measure.haar ∧ Integrable (fun y : G k n => ft Φ (vec y.valᵀ) * exp (σ * lnd y)) Measure.haar) →
  ∃ Z : ℂ → ℂ, ArchimedeanWhittaker.IsEntireBoundedInStrips Z ∧ ∀ w : ℂ, σ₀ ≤ w.re → Z w = ∫ y, Φ (vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar ∧
    Z (n - w) = ∫ y, ft Φ (vec y.valᵀ) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar

end GeneralLinearForms.EisensteinSums
