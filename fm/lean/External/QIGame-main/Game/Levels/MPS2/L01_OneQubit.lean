import Game.Levels.MPS

World "MPS2"
Level 1
Title "The state as a vector"

Introduction "
Matrix Product State World I studied the amplitudes on a ring and ended with their squared
norm. This world builds the whole state, as a vector of the register of Induction World,
for qubits.

Take matrices $A_0$ and $A_1$ of bond dimension $D$ and a matrix $B$ of the same size. On
$n + 1$ qubits they define the vector

$\\sum \\operatorname{tr}(B A_{s_0} \\cdots A_{s_n})\\, |s_0 \\cdots s_n\\rangle$,

summed over all configurations $s_0 \\cdots s_n$. A number times a vector is written with `•`.
$B$ is a boundary matrix. For $B = 1$ this is the state on a ring, and the coefficient is
the amplitude `amp` of Matrix Product State World I. That reading is what the definition is meant to express;
the game does not prove it. `B` is kept general so that the vector can be built one qubit
at a time: adding a qubit moves its matrix into $B$, and $B = 1$ at the end closes the ring.

In the game the vector is `mpsVec A n B`, and it is defined one qubit at a time, as the
register is. For one qubit:

`mpsVec_zero : mpsVec A 0 B = ∑ s, trace (B * A s) • bket s`

The index `s` of a qubit takes the two values `0` and `1`, so the sum has two terms,

`sum_two : ∑ s, f s = f 0 + f 1`,

and `bket s` is the basis vector with the label `s`:

`bket_zero : bket 0 = ket0` and `bket_one : bket 1 = ket1`.

Work the vector out for the GHZ tensor of Matrix Product State World I, `ghz_zero : ghz 0 = P0` and
`ghz_one : ghz 1 = P1`.
"

namespace QI

/-- On one qubit the GHZ tensor with boundary matrix $B$ gives $\operatorname{tr}(B P_0)\,|0\rangle + \operatorname{tr}(B P_1)\,|1\rangle$. -/
Statement ghz_one_site (B : Mat 2) :
    mpsVec ghz 0 B = trace (B * P0) • ket0 + trace (B * P1) • ket1 := by
  Hint "Unfold the vector on one qubit with `mpsVec_zero`."
  Hint (hidden := true) "Type `rw [mpsVec_zero]`."
  rw [mpsVec_zero]
  Hint "Write the sum as its two terms with `sum_two`."
  Hint (hidden := true) "Type `rw [sum_two]`."
  rw [sum_two]
  Hint "Replace `ghz 0` and `ghz 1` by the projectors."
  rw [ghz_zero, ghz_one]
  Hint "Replace `bket 0` and `bket 1` by the basis vectors."
  Hint (hidden := true) "Type `rw [bket_zero, bket_one]`."
  Branch
    rw [bket_zero]
    Hint "The next rule is `bket_one`, the last of this step."
    Hint (hidden := true) "Type `rw [bket_one]`."
    rw [bket_one]
  rw [bket_zero, bket_one]

end QI

Conclusion "With $B = 1$ both traces are one, and the vector is $|0\\rangle + |1\\rangle$. Every sum over a qubit index is opened in this way."

NewDefinition QI.bket QI.mpsVec QI.P0 QI.P1
NewTheorem QI.mpsVec_zero QI.sum_two QI.bket_zero QI.bket_one

open QI
