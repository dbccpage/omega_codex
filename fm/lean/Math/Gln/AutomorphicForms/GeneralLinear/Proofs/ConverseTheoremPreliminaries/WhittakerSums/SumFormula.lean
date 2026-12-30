import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.AutomorphicExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareSumExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m n : ℕ} {T : Finset (Pl k)} {M : (Ad k)ˣ}

theorem uw_eq_tsum₂ (a : G k m → ℂ) (W : G k (m + 1) → ℂ) (g : G k (m + 1)) :
    uw a W g = ∑' γ : RationalUnipotentCosets k m, W (up m.le_succ (rat γ.out) * g) * a (rat γ.out) := by
  simp only [uw, sumOverUnipotentCosets, rs, mul_one]

end GeneralLinearForms.Proofs₂.PoincareSumExpansion
