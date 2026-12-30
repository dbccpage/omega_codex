import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.BlocksInterleaving

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {k V ι κ ν N : Type} [Field k] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {s : V → ℕ}
variable (s) in
def monomialEvaluationMatrix (ψ : JetModuleSystems.PolynomialModuleStructure V k ν) (w : ν → k) : Matrix ν (ExponentBox₅ s) k := fun y e => (ψ (monomial (mon e) 1) *ᵥ w) y

end JetModuleSystems.S
