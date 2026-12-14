import Game.Levels.MPS.L04_Uniform

World "MPS"
Level 5
Title "The GHZ state"

Introduction "
A matrix product state with bond dimension two that is not a product state on two or
more sites: the GHZ state, here without its normalisation. Its tensor `ghz` consists of the two projectors

`ghz_zero : ghz 0 = P0`

`ghz_one : ghz 1 = P1`

where $P_0$ projects onto $|0\\rangle$ and $P_1$ onto $|1\\rangle$. They satisfy $P_0^2 = P_0$, $\\operatorname{tr} P_0 = 1$ and $P_0 P_1 = 0$:

`P0_sq : P0 * P0 = P0`, `trace_P0 : trace P0 = 1`, and `P0_mul_P1 : P0 * P1 = 0`.

The statement has two halves. The configuration of all zeros has amplitude one: that is
level 4, `wprod_idem`, for the tensor `ghz`. And a configuration in which a zero is
followed by a one has amplitude zero, whatever the rest of the chain is, because the two
projectors are orthogonal; there you also need `trace_zero : trace 0 = 0`.
"

namespace QI

/-- In the GHZ state the configuration of all zeros has amplitude one, and a configuration that begins with a zero followed by a one has amplitude zero. -/
Statement ghz_amp (n : Nat) (w : List (Fin 2)) :
    amp ghz (List.replicate (n + 1) 0) = 1 ∧ amp ghz (0 :: 1 :: w) = 0 := by
  constructor
  Hint (strict := true) (hidden := true) "First half. State as a fact `h` that the ordered product of `ghz` along `List.replicate (n + 1) 0` is `ghz 0`."
  Hint (strict := true) (hidden := true) "Type `have h : wprod ghz (List.replicate (n + 1) 0) = ghz 0`."
  have h : wprod ghz (List.replicate (n + 1) 0) = ghz 0
  Hint "This is level 4 for the tensor `ghz` and the index `0`. Apply `wprod_idem`."
  Hint (hidden := true) "Type `apply wprod_idem`."
  apply wprod_idem
  Hint (hidden := true) "Level 4 asks that `ghz 0 * ghz 0 = ghz 0`. Write `ghz 0` as the projector with `ghz_zero`. Type `rw [ghz_zero]`."
  rw [ghz_zero]
  Hint (hidden := true) "The goal is now `P0 * P0 = P0`, one of the facts listed in the introduction. Type `exact P0_sq`."
  exact P0_sq
  Hint (strict := true) (hidden := true) "You now have `h`. Unfold the amplitude, use `h`, and finish with `ghz_zero` and `trace_P0`. Type `rw [amp_def, h, ghz_zero, trace_P0]`."
  Branch
    rw [amp_def]
    Hint (hidden := true) "Go on with `h`. Type `rw [h]`."
    rw [h]
    Hint (hidden := true) "Go on with `ghz_zero`. Type `rw [ghz_zero]`."
    rw [ghz_zero]
    Hint (hidden := true) "Go on with `trace_P0`. Type `rw [trace_P0]`."
    rw [trace_P0]
  rw [amp_def, h, ghz_zero, trace_P0]
  Hint "Second half, the domain wall. Unfold the amplitude, peel off the first two sites, and replace `ghz 0` and `ghz 1` by the projectors."
  Hint (hidden := true) "Type `rw [amp_def, wprod_cons, wprod_cons, ghz_zero, ghz_one]`."
  Branch
    rw [amp_def]
    Hint "The next rule is `wprod_cons`; four rules of this step are left."
    Hint (hidden := true) "Type `rw [wprod_cons]`."
    rw [wprod_cons]
    Hint "The next rule is `wprod_cons`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [wprod_cons]`."
    rw [wprod_cons]
    Hint "The next rule is `ghz_zero`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [ghz_zero]`."
    rw [ghz_zero]
    Hint "The next rule is `ghz_one`, the last of this step."
    Hint (hidden := true) "Type `rw [ghz_one]`."
    rw [ghz_one]
  rw [amp_def, wprod_cons, wprod_cons, ghz_zero, ghz_one]
  Hint (hidden := true) "The goal contains `P0 * (P1 * …)`. Bring the projectors together with `← mul_assoc`; they are orthogonal, so `P0_mul_P1` applies. Type `rw [← mul_assoc, P0_mul_P1]`."
  Branch
    rw [← mul_assoc]
    Hint (hidden := true) "Go on with `P0_mul_P1`. Type `rw [P0_mul_P1]`."
    rw [P0_mul_P1]
  rw [← mul_assoc, P0_mul_P1]
  tidy
  Hint (hidden := true) "What remains is the trace of zero. Use `trace_zero`. Type `rw [trace_zero]`."
  rw [trace_zero]

end QI

Conclusion "The same argument gives amplitude one for the configuration of all ones. Every configuration that is not uniform contains, somewhere around the ring, a zero followed by a one. By translation invariance (level 1) its amplitude is therefore zero. On a ring of at least one site the state is the unnormalised GHZ state $|00\\cdots0\\rangle + |11\\cdots1\\rangle$."

NewDefinition QI.ghz QI.P0 QI.P1
NewTheorem QI.ghz_zero QI.ghz_one QI.P0_sq QI.P1_sq QI.trace_P0 QI.trace_P1 QI.P0_mul_P1 QI.P1_mul_P0 QI.zero_mul QI.mul_zero QI.trace_zero QI.wprod_idem

open QI
