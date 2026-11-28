import SymmetricGates
import Computation.ParsimoniousPatchAlgebra

/-! Finite relOr3 comparison from lean4/Computation/ParsimoniousPatchAlgebra.lean at 25f6b6b2db89bb77b968e6746528e0d95a805cb0. -/
namespace SourceComparison
open OmegaCodex.Computation.ParsimoniousPatchAlgebra

open ComputationReview.SymmetricGates
theorem relative_nand_source (r a b : Bool) : relOr3 r (!a) (!b) = liftGate nand r a b := by
  cases r <;> cases a <;> cases b <;> decide
end SourceComparison
#print axioms SourceComparison.relative_nand_source
