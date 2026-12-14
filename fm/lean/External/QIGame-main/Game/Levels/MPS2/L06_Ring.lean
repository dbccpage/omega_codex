import Game.Levels.MPS2.L05_Boundary

World "MPS2"
Level 6
Title "The ring"

Introduction "
On a ring there is no boundary: $B = 1$. Level 5 is in your list as `ghz_vec_boundary`. The
traces that remain are `trace_P0 : trace P0 = 1` and `trace_P1 : trace P1 = 1`.
"

namespace QI

/-- On a ring of $n + 1$ qubits the GHZ tensor gives $|00\cdots0\rangle + |11\cdots1\rangle$. -/
Statement ghz_vec (n : Nat) : mpsVec ghz n 1 = kpow ket0 n + kpow ket1 n := by
  Hint "Use level 5 for the boundary matrix `1`."
  Hint (hidden := true) "Type `rw [ghz_vec_boundary]`."
  rw [ghz_vec_boundary]
  tidy
  Hint "Both projectors have trace one."
  Hint (hidden := true) "Type `rw [trace_P0, trace_P1]`."
  Branch
    rw [trace_P0]
    Hint "The next rule is `trace_P1`, the last of this step."
    Hint (hidden := true) "Type `rw [trace_P1]`."
    rw [trace_P1]
  rw [trace_P0, trace_P1]
  tidy

end QI

Conclusion "Both weights are one. Level 5 of Matrix Product State World I found the same pattern in the amplitudes: one for a uniform configuration, zero across a domain wall. That the coefficients of `mpsVec` are those amplitudes is the reading of level 1, which the game does not prove."

NewTheorem QI.ghz_vec_boundary QI.trace_P0 QI.trace_P1

open QI
