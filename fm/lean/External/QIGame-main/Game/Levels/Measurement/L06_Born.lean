import Game.Levels.Measurement.L05_TwoOutcomes

World "Measurement"
Level 6
Title "The Born rule"

Introduction "
$P_0$ is the projector onto $|0\\rangle$: as a matrix it has a single entry $1$, in the upper left
corner. It acts on the basis states by

`P0_ket0 : P0 *ᵥ ket0 = ket0` and `P0_ket1 : P0 *ᵥ ket1 = 0`.

Measure the qubit in the state $|{+}\\rangle$ in the basis $|0\\rangle$, $|1\\rangle$. The Born rule gives the
outcome $0$ the weight $\\langle {+}|P_0|{+}\\rangle$. The answer should be one half, which the game
writes `c * c`.

The other outcome has the projector $P_1$, onto $|1\\rangle$, with `P0_add_P1 : P0 + P1 = 1`. You
do not need it in the proof; the conclusion comes back to it.
"

namespace QI

/-- In the state $|{+}\rangle$ the outcome $0$ has weight one half. -/
Statement born_half : ⟪ketp, P0 *ᵥ ketp⟫ = c * c := by
  Hint "First work out `P0 *ᵥ ketp`: unfold `ketp`, let `P0` pass the number and the sum, and use its action on the two basis states."
  Hint (hidden := true) "Type `rw [ketp_def, mulVec_smul, mulVec_add, P0_ket0, P0_ket1]`."
  Branch
    rw [ketp_def]
    Hint "The next rule is `mulVec_smul`; four rules of this step are left."
    Hint (hidden := true) "Type `rw [mulVec_smul]`."
    rw [mulVec_smul]
    Hint "The next rule is `mulVec_add`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [mulVec_add]`."
    rw [mulVec_add]
    Hint "The next rule is `P0_ket0`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [P0_ket0]`."
    rw [P0_ket0]
    Hint "The next rule is `P0_ket1`, the last of this step."
    Hint (hidden := true) "Type `rw [P0_ket1]`."
    rw [P0_ket1]
  rw [ketp_def, mulVec_smul, mulVec_add, P0_ket0, P0_ket1]
  tidy
  Hint (hidden := true) "The goal is `⟪c • (ket0 + ket1), c • ket0⟫ = c * c`. Pull the two numbers out as in level 3, with `inner_smul_right`, `inner_smul_left` and `conj_c`, and expand the sum in the left slot with `inner_add_left`."
  rw [inner_smul_right, inner_smul_left, conj_c, inner_add_left]
  Hint (hidden := true) "Put in the two overlaps of basis states: `⟪ket0, ket0⟫` and `⟪ket1, ket0⟫`, from level 1."
  rw [inner_ket0_ket0, inner_ket1_ket0]
  tidy

end QI

Conclusion "Since $2c^2 = 1$, the weight $c^2$ is one half. This is the Born rule applied to one normalised state and one projector. For the other outcome: $P_0 + P_1 = 1$, so by the second half of level 5 the two weights add up to $\\langle {+}|{+}\\rangle$, which is $1$ by level 4. The weight of the outcome $1$ is therefore $1 - c^2$, also one half."

NewDefinition QI.P0 QI.P1
NewTheorem QI.P0_ket0 QI.P0_ket1 QI.P0_add_P1 QI.two_outcomes

open QI
