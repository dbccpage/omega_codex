import Game.Levels.Channel.L05_Coherence

World "Channel"
Level 6
Title "The partial trace"

Introduction "
Where does a channel come from? From ignoring part of a larger system.

For an operator on two systems, $\\operatorname{tr}_2$, written `tr₂`, traces out the second one. On a tensor product, $\\operatorname{tr}_2(A \\otimes B) = (\\operatorname{tr} B)\\,A$:

`ptrace_kron : tr₂ (A ⊗ B) = trace B • A`,

and $\\operatorname{tr}_2$ is linear:

`ptrace_add : tr₂ (A + B) = tr₂ A + tr₂ B` and `ptrace_smul : tr₂ (z • A) = z • tr₂ A`.

Here `z • A` is the operator `A` multiplied by the number `z`. A factor `1` of this kind,
`1 • A`, is routine as well: `tidy` removes it, and by hand the rule is `one_smul : 1 • A = A`
from Pauli World.

If $M$ is the state of both systems, $\\operatorname{tr}_2 M$ is the state of the first alone: for every
observable $A$ of the first system, $\\operatorname{tr}((\\operatorname{tr}_2 M)A) = \\operatorname{tr}(M(A \\otimes 1))$. (This
property is stated here and not used in the levels.) Type `tr₂` as `tr\\_2`.
"

namespace QI

/-- The reduced state of a product state is its first factor. -/
Statement ptrace_prod {m n : Nat} (ρ : Mat m) (σ : Mat n) (h : trace σ = 1) : tr₂ (ρ ⊗ σ) = ρ := by
  Hint "Use the rule for a tensor product, `ptrace_kron`, then simplify with the assumption."
  Hint (hidden := true) "Type `rw [ptrace_kron, h]`."
  Branch
    rw [ptrace_kron]
    Hint "The next rule is `h`, the last of this step."
    Hint (hidden := true) "Type `rw [h]`."
    rw [h]
  rw [ptrace_kron, h]
  tidy

end QI

Conclusion "When two systems are in a product state, ignoring one of them leaves the state of the other as it is. The interesting case is when they have interacted."

NewDefinition QI.ptrace
NewTheorem QI.ptrace_kron QI.ptrace_add QI.ptrace_smul QI.dephase_acts

open QI
