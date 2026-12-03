import Mathlib
import analysis.matrix_signing.arithmetic.BinaryMultiplySemantics
import analysis.matrix_signing.machines.BinaryExpressionEvaluator
import analysis.matrix_signing.arithmetic.RationalAddPorts
import analysis.matrix_signing.arithmetic.RationalSubtractPorts
import analysis.matrix_signing.arithmetic.RationalSignPorts
import analysis.matrix_signing.machines.BinaryFloorBridge
import analysis.matrix_signing.matrices.PivotHistoryBounds
import analysis.matrix_signing.matrices.SavedPivotStack
import analysis.matrix_signing.potential.EnsembleForcesNegative
import analysis.matrix_signing.complexity.PolynomialCoordinates
import analysis.matrix_signing.complexity.PolynomialRoundedStep
import analysis.matrix_signing.complexity.PolynomialCurvature
import analysis.matrix_signing.complexity.PolynomialMatrixSum
import analysis.matrix_signing.complexity.PolynomialVariance
import analysis.matrix_signing.complexity.PolynomialOriginalFields
import analysis.matrix_signing.realization.OriginalMachine
import analysis.matrix_signing.complexity.PolynomialOriginalOutput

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
