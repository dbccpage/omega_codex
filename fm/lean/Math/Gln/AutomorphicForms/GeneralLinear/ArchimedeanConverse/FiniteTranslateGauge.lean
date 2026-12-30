import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def FiniteAdelicTranslateGauge : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ) (S : Finset (Pl k)) a (sh : G k n → ℂ) w (y : G k n), IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff 1 S a sh → (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) → glInfiniteComponent y = 1 →
  IsDominatedByGauge S (fun g => WhittakerProduct₂ w sh (g * y)) ∧ Fam S 1 (fun g => WhittakerProduct₂ w sh (g * y)) ∧
  ∃ e : ℕ, ∀ (z : (EE k)ˣ) g, ‖WhittakerProduct₂ w sh (jE (blockScalarDiagonal n z) * g * y)‖ ≤ (‖z.val‖ + ‖z.inv‖) ^ e * ‖WhittakerProduct₂ w sh (g * y)‖

end GeneralLinearForms.ArchimedeanConverse
