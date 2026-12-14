import Game.Levels.MPS2.L04_OneMore

World "MPS2"
Level 5
Title "The GHZ vector with a boundary"

Introduction "
Now the claim for any number of qubits: the vector is

`trace (B * P0) • kpow ket0 n + trace (B * P1) • kpow ket1 n`,

where `kpow ket0 n` is $|00\\cdots0\\rangle$ on $n + 1$ qubits. The proof is an induction on `n`, and the
statement is made for every boundary matrix: `∀ B` reads \"for all `B`\". This is needed,
because the step for `B` uses the claim on fewer qubits for the two other boundary matrices
$P_0 B$ and $P_1 B$.

A goal that starts with `∀ B` is opened with `intro B`, as a goal `P → Q` is opened with
`intro h`: you are given an arbitrary `B` and prove the statement for it. Start the
induction first and open `∀ B` afterwards, inside each of its two cases. Then the induction
hypothesis `ih` also starts with `∀ B`. An assumption that holds for all `B` is used like a
rule: `rw [ih]` looks for `mpsVec ghz n` with some boundary matrix in the goal and uses `ih`
for the matrix it finds. If you fix `B` before the induction, the hypothesis holds for that
one `B` only, and this proof needs it for `P0 * B` and `P1 * B`.

The traces that appear are those of levels 2 and 3. A rule with an assumption takes it
after its name, as `finSum_congr h` did in Induction World: `trace_same P0_sq` is level 2
for the projector `P0`, and `trace_diff P1_mul_P0` is level 3 for `P0` in front and `P1` at
the back.

A number moves out of a tensor product of vectors:

`smul_kprod : (a • u) ⊗ᵥ v = a • (u ⊗ᵥ v)`

Level 1 is in your list as `ghz_one_site`, and level 4 as `ghz_step`.
"

namespace QI

/-- For every boundary matrix $B$, the GHZ tensor on $n + 1$ qubits gives $\operatorname{tr}(B P_0)\,|00\cdots0\rangle + \operatorname{tr}(B P_1)\,|11\cdots1\rangle$. -/
Statement ghz_vec_boundary (n : Nat) : ∀ B : Mat 2,
    mpsVec ghz n B = trace (B * P0) • kpow ket0 n + trace (B * P1) • kpow ket1 n := by
  Hint (hidden := true) "Induction on `n`: first one qubit, then one qubit more. Leave the `∀` closed for now."
  Hint (hidden := true) "Type `induction n with n ih`."
  induction n with n ih
  intro B
  Hint "Unfold the two product states on one qubit with `kpow_zero`. What is left is level 1, `ghz_one_site`."
  Hint (hidden := true) "Type `rw [kpow_zero, kpow_zero, ghz_one_site]`."
  Branch
    rw [kpow_zero]
    Hint "The next rule is `kpow_zero`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [kpow_zero]`."
    rw [kpow_zero]
    Hint "The next rule is `ghz_one_site`, the last of this step."
    Hint (hidden := true) "Type `rw [ghz_one_site]`."
    rw [ghz_one_site]
  rw [kpow_zero, kpow_zero, ghz_one_site]
  intro B
  Hint "Split the vector into its two branches with `ghz_step`, and use `{ih}` once for each branch. Lean takes `P0 * {B}` for the boundary matrix in the first and `P1 * {B}` in the second."
  Hint (hidden := true) "Type `rw [ghz_step, {ih}, {ih}]`."
  Branch
    rw [ghz_step]
    Hint "The next rule is `{ih}`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [{ih}]`."
    rw [ih]
    Hint "The next rule is `{ih}`, the last of this step."
    Hint (hidden := true) "Type `rw [{ih}]`."
    rw [ih]
  rw [ghz_step, ih, ih]
  Hint "Four traces, taken from left to right. The first has `P0` at both ends: `trace_same P0_sq`. The second has `P0` in front and `P1` at the back: `trace_diff P1_mul_P0`. The third and fourth are their mirror images, with `P0_mul_P1` and `P1_sq`."
  Hint (hidden := true) "Type `rw [trace_same P0_sq, trace_diff P1_mul_P0, trace_diff P0_mul_P1, trace_same P1_sq]`."
  Branch
    rw [trace_same P0_sq]
    Hint "The next rule is `trace_diff P1_mul_P0`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [trace_diff P1_mul_P0]`."
    rw [trace_diff P1_mul_P0]
    Hint "The next rule is `trace_diff P0_mul_P1`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [trace_diff P0_mul_P1]`."
    rw [trace_diff P0_mul_P1]
    Hint "The next rule is `trace_same P1_sq`, the last of this step."
    Hint (hidden := true) "Type `rw [trace_same P1_sq]`."
    rw [trace_same P1_sq]
  rw [trace_same P0_sq, trace_diff P1_mul_P0, trace_diff P0_mul_P1, trace_same P1_sq]
  tidy
  Hint "First move both numbers out of the tensor products with `smul_kprod`. Then write both product states on the right with `kpow_succ`, by which `kpow ket0 (n + 1)` is `kpow ket0 n ⊗ᵥ ket0`."
  Hint (hidden := true) "Type `rw [smul_kprod, smul_kprod, kpow_succ, kpow_succ]`."
  Branch
    rw [smul_kprod]
    Hint "The next rule is `smul_kprod`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [smul_kprod]`."
    rw [smul_kprod]
    Hint "The next rule is `kpow_succ`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [kpow_succ]`."
    rw [kpow_succ]
    Hint "The next rule is `kpow_succ`, the last of this step."
    Hint (hidden := true) "Type `rw [kpow_succ]`."
    rw [kpow_succ]
  rw [smul_kprod, smul_kprod, kpow_succ, kpow_succ]

end QI

Conclusion "Whatever the boundary matrix, only $|00\\cdots0\\rangle$ and $|11\\cdots1\\rangle$ can appear, with the coefficients $\\operatorname{tr}(B P_0)$ and $\\operatorname{tr}(B P_1)$. The terms that mix them dropped out because $P_0$ and $P_1$ are orthogonal."

NewTheorem QI.smul_kprod QI.ghz_step QI.P0_sq QI.P1_sq QI.P0_mul_P1 QI.P1_mul_P0

open QI
