# Items 1 and 2, plus scaled unitarity (2026-11-16)

Directory: `booked_phase_round0`. This folder was rebuilt today after it was deleted from the laptop
between sessions; there is now a local git snapshot. Lean 4.33.0, core only. Every theorem below
depends on ⊆ {propext, Quot.sound}: no Classical.choice, sorry or native_decide (see
`report/lean_axioms_all.txt`, `_choiccz.txt`, `_unitarity.txt`).

## Item 1: the normalised semantics bridge (`Normalised.lean`)
`projEquivU_correct`. The procedure accepts iff a·run C1 = b·run C2 on all basis inputs and outputs,
for nonzero a, b with |a|²·2^{h1} = |b|²·2^{h2}. With U_C = run C/(√2)^{h(C)}, that is
U1 = z·U2 with |z| = 1.
Fixtures: HH = I, (SH)³ = e^{iπ/4}I, S ≠ I.

## Item 2: Clifford+CCZ map equivalence (`ChoiCCZ.lean`)
* `choiInnerCCZ_correct`: the Choi inner product of two H/S/CX/CCZ circuits is one booked CQ
  presentation.
* `bigCQ_book`: one evaluation has 2^(#CCZ1+#CCZ2) AQ branches.
* `projEquivCCZ_correct` decides equality up to a scalar. `projEquivCCZU_correct` decides normalised
  equality up to a phase.
* Fixtures: CCZ² = I, CCZ ≠ I, CCZ is symmetric in its qubits, Toffoli² = I.

## Item 3 (both referees' top next step): scaled unitarity (`Unitarity.lean`)
* `run_norm`: Σ_y |run C ψ (y)|² = 2^{h(C)}·Σ_y |ψ(y)|² for every well-formed circuit and state.
* `choi_norm`: ‖C‖² = 2^{q+h(C)}.
* `equivOne_correct`: the cross overlap alone decides normalised equivalence up to a unit-modulus
  scalar, with **no** nonzero clause and **one** evaluation at 2^(#CCZ1+#CCZ2) AQ branches. The
  older procedures needed three evaluations, 2^{2c1} + 2^{c1+c2} + 2^{2c2} branches in total.
* Fixtures: same as items 1 and 2, decided with one evaluation each.

## Referees (Round 23, independent)
* Both found items 1 and 2 sound, with no cheats.
* Fable brute-forced normalised numpy matrices against Lean `#eval`: 641/641 random pairs agreed
  (q ≤ 3, 134 with CCZ). The norm identity held for all 1282 circuits.
* Both flagged three things:
  * Item 1's extra check was vacuous until unitarity was proved.
  * The "nonzero" clause was always true.
  * The branch count was understated, because three evaluations were run.

  `Unitarity.lean` fixes all three.
* Novelty: none claimed. Choi/Hilbert–Schmidt tests, path sums and branching on non-Clifford gates
  are known. Fable notes that stabilizer-rank methods beat 2 branches per CCZ. What is new is the
  core-Lean, axiom-minimal artifact.

## Still open
* Cost is a branch count, not a bit-cost bound. `steps_le` bounds `eval` alone, and nothing composes
  it with compile size or integer growth.
* Branches are not deduplicated, and there is no stabilizer-rank-style improvement.
