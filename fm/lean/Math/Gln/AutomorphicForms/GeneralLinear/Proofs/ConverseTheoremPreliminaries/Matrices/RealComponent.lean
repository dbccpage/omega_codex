import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.SuperdiagonalMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSuperdiagonal
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem gr_eq [IsTotallyReal k] (τ : k →+* ℂ) {g h : G k n} (e : glInfiniteComponent g = glInfiniteComponent h) : gr τ g = gr τ h := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  have := congrArg (fun u : GL (Fin n) (EE k) => u.val i j) e
  change pinf (g.val i j) = pinf (h.val i j) at this
  change (pinf (g.val i j)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ =
    (pinf (h.val i j)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩
  rw [this]

end
