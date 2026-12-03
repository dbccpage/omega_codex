import Mathlib
import Analysis.MatrixSigning.Arithmetic.BinaryMultiplySemantics
import Analysis.MatrixSigning.Machines.BinaryExpressionEvaluator
import Analysis.MatrixSigning.Arithmetic.RationalAddPorts
import Analysis.MatrixSigning.Arithmetic.RationalSubtractPorts
import Analysis.MatrixSigning.Arithmetic.RationalSignPorts
import Analysis.MatrixSigning.Machines.BinaryFloorBridge
import Analysis.MatrixSigning.Matrices.PivotHistoryBounds
import Analysis.MatrixSigning.Matrices.SavedPivotStack
import Analysis.MatrixSigning.Potential.EnsembleForcesNegative
import Analysis.MatrixSigning.Complexity.PolynomialCoordinates
import Analysis.MatrixSigning.Complexity.PolynomialRoundedStep
import Analysis.MatrixSigning.Complexity.PolynomialCurvature
import Analysis.MatrixSigning.Complexity.PolynomialMatrixSum
import Analysis.MatrixSigning.Complexity.PolynomialVariance
import Analysis.MatrixSigning.Complexity.PolynomialOriginalFields
import Analysis.MatrixSigning.Realization.OriginalMachine
import Analysis.MatrixSigning.Complexity.PolynomialOriginalOutput

namespace OAI

section

namespace CurrentKS
open Realization

theorem originalMachine_polynomial : ∃ C degree : ℕ,0<C ∧ ∀ x,Admissible x →
    originalMachineTicks x≤C*(x.length+1)^degree := by
  have h := runsPoly_originalSigning (fun x : {x : Input // Admissible x} => x.val)
    (isPoly_self (fun x : {x : Input // Admissible x} => x.val.length)) (fun x => x.property)
  obtain ⟨p,hp⟩ := h.cost
  refine ⟨p.coefficient+1,p.degree,Nat.succ_pos _,?_⟩
  intro x hx
  exact ((hp ⟨x,hx⟩).trans (p.eval_le_input_polynomial x.length)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ p.coefficient))

theorem deterministic_rank_one_signing : DeterministicRankOneSigning :=
  deterministic_of_original_cost originalMachine_polynomial

end CurrentKS

end

end OAI
