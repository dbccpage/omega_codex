import Game.Levels.Channel.L09_Joint

World "Channel"
Level 10
Title "Dephasing from a unitary"

Introduction "
The closing level of this world. Ignore the environment: take $\\operatorname{tr}_2$ of the joint state.

The partial trace needs the traces of the four environment operators of level 9:

`trace_P0 : trace P0 = 1` and `trace_P1 : trace P1 = 1`

`trace_P0_X : trace (P0 * X) = 0` and `trace_P1_X : trace (P1 * X) = 0`

The last two say that the off-diagonal matrices of level 9 have no diagonal entry: the
two records of the environment, $|0\\rangle$ and $|1\\rangle$, are orthogonal.
Factors `1` and `0` in front of operators will appear, and the zero terms they leave.
Removing them is routine, the work of `tidy`, as in level 6. By hand the step needs
`one_smul` and `add_zero`, which you have, and two new rules:
`zero_smul : 0 • A = 0` and `zero_add : 0 + A = A`.

You supply the initial state $\\sigma$ of the environment. The level asks for a pure state:
Hermitian, equal to its own square, and of trace one. A Hermitian matrix equal to its own
square is a projector, and trace one makes it the projector onto a single normalised
vector. These three conditions need no notion of positivity.
"

namespace QI

/-- Dephasing is a unitary interaction with an environment qubit in a pure state, followed by the partial trace. -/
Statement dilation :
    ∃ σ : Op, σᴴ = σ ∧ σ * σ = σ ∧ trace σ = 1 ∧
      ∀ ρ : Op, tr₂ (CNOT * (ρ ⊗ σ) * CNOTᴴ) = dephase ρ := by
  Hint (hidden := true) "Supply the state of the environment. It is the one on the second factor in `CNOT_env` of level 8."
  use P0
  constructor
  exact P0_adjoint
  constructor
  exact P0_sq
  constructor
  Hint (hidden := true) "The trace of this state is one."
  exact trace_P0
  intro ρ
  Hint (hidden := true) "Replace `CNOTᴴ` by `CNOT` and insert the joint state of level 9. The two results are `CNOT_adjoint` and `joint`."
  rw [CNOT_adjoint, joint]
  Hint (hidden := true) "The partial trace of a sum of four terms: `ptrace_add`, once for each of the three plus signs."
  rw [ptrace_add, ptrace_add, ptrace_add]
  rw [ptrace_kron, ptrace_kron, ptrace_kron, ptrace_kron]
  Hint (hidden := true) "Evaluate the four traces in the order in which they stand, with the four rules of the introduction."
  rw [trace_P0, trace_P0_X, trace_P1_X, trace_P1]
  tidy
  rw [dephase_def]

end QI

Conclusion "
Dephasing is unitary evolution of the qubit together with an environment, seen by someone
who has only the qubit. Level 9 showed that the coherence is still there in the pair; this
level shows that the qubit alone has none. That is decoherence in its smallest example.

Every channel on a finite-dimensional system can be written in this way, with a large
enough environment in a pure state and a suitable unitary: this is the Stinespring
dilation, which the game does not prove. Your choice was not forced: $P_1$ is another pure
state that works. The equality of the two maps alone holds for every $\\sigma$ of trace one with
$\\operatorname{tr}(\\sigma X) = 0$, pure or mixed; a mixed one does not satisfy the condition
$\\sigma^2 = \\sigma$ that this level asks for.

What the level proves in Lean is the three equations for $P_0$ and the equality of the two
maps for every $\\rho$. Said in words only: that density operators are positive and the maps
of level 2 completely positive, that the three equations describe exactly the pure
states, and that `CNOT` is unitary (level 7 together with `CNOT * CNOT = 1`).
"

NewTheorem QI.joint QI.trace_P0 QI.trace_P1 QI.trace_P0_X QI.trace_P1_X QI.zero_smul QI.zero_add

open QI
