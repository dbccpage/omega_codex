import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def BigCellOpenSmoothComponents : Prop := ∀ n : ℕ, ∃ (O : Set (Mx n ℝ)) (τ : Mx n ℝ → Fin n → ℝ) (ζ : Mx n ℝ → Mx n ℝ), IsOpen O ∧ ContDiffOn ℝ (⊤ : ℕ∞) τ O ∧
  ContDiffOn ℝ (⊤ : ℕ∞) ζ O ∧ (∀ x ∈ O, ∃ (y z : GL (Fin n) ℝ) (t : Fin n → ℝˣ), Uni y ∧ Uni z ∧ of x = (y * dg t * wl n * z).val) ∧
  ∀ (y z : GL (Fin n) ℝ) (t : Fin n → ℝˣ), Uni y → Uni z → of.symm (y * dg t * wl n * z).val ∈ O ∧
    τ (y * dg t * wl n * z).val = (fun i => (t i).val) ∧ ζ (y * dg t * wl n * z).val = z.val

end GeneralLinearForms.GodementJacquet
