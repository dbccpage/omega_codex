import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.OrthogonalVanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def FiniteMeanBandIntegralNonzero : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (h0 : 0 < m) (D : G k m → ℂ) X χ M₀ φ hφ (a b : ℝ), Chr X χ M₀ → Continuous D → IsInvariantRationalUnipotentFromRow m D → IntegrableOnDetBands D → Ety X χ D →
  Pure ⟨m, h0, φ, hφ⟩ → bd (fun h => D h * φ h) a b ≠ 0 → ∃ φ' : G k m → ℂ, InCuspidalClass ⟨m, h0, φ, hφ⟩ φ' ∧ Lev Set.univ M₀ φ' ∧ Ety X (fun x => (χ x)⁻¹) φ' ∧ bd (fun h => D h * φ' h) a b ≠ 0

end GeneralLinearForms.ArchimedeanConverse
