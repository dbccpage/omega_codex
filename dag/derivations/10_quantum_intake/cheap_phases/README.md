# Cheap phases: which booked phases keep a presentation cheap to simulate

DER-9820 to DER-9824. Attack plan of 2026-11-16, milestones M1 to M5 (M0 was a reuse audit,
M6 a scoping note and M7 the write-up; neither adds a node). Every result here is a known
landmark. The point is the route: each one is reached from the ledger's booked half steps,
not imported.

| Node | Module | Result | Landmark |
|---|---|---|---|
| DER-9820 | `CheapPhases.CliffordFromBookedPhases` | `P V P = ζ8 H`; V and P generate 24 classes up to phase, permuting 6 pointing rays; 8 if either half step is dropped | single-qubit Clifford group |
| DER-9821 | `CheapPhases.SymplecticPresentation` | conjugation is a symplectic F2 map plus signs: 24 = 4 × 6; the five booked two-register gates reach all 720 of `Sp(4, F2)`, 36 without the controlled sign | Clifford mod Pauli = `Sp(2n, F2)` |
| DER-9822 | `CheapPhases.WeightsFromTable` | 6 and 60 stabilizer states, weights 0 or `1/2^k`, `k` read from the stabilizer table | Gottesman–Knill (weights) |
| DER-9823 | `CheapPhases.EighthTurnBoundary` | `T^2 = P`; `T X T^H` is no Pauli up to phase; no power of `H T` is scalar (every power) | the T boundary |
| DER-9824 | `CheapPhases.QutritWigner` | 12 qutrit stabilizer states with tables that glue; negative mass `1/3` and `2/9` past them | Gross, odd N (fixtures) |

Receipts: `<module>/lean.json` in this folder (79 theorems, axioms within propext and
Quot.sound). Rust: `code/rust/checks/checks_g07/tests/test_cheap_phases.rs` (exact replay;
stabilizer weights for one to four registers, 6, 60, 1080 and 36720 states, with affine
supports) and `code/rust/checks/checks_g09/tests/test_cheap_phases_mutations.rs` (two
statement mutations per module).

What is unconditional: the algebra. The booked half steps up to the quarter turn close on a
finite Bool table; one more half step, the eighth turn, does not. What stays conditional, and
is cited only: that no cheap classical simulation exists past the boundary (BQP ≠ BPP type,
open everywhere). Qubit Wigner positivity (M6) is a scoping note in the project Library, not a
node: in one frame all six pointing states are nonnegative, but only 12 of the 24 classes keep
that frame.

No novelty is claimed for any node.
