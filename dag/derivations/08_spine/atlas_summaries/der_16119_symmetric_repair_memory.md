# DER-16119: Rust census of symmetric repair memory

The Lean module `WitnessedDifference.SymmetricRepairMemory` states four results and no others.

`history_collision` says that an encoder of the binary words of length `k` into values below `bound` sends two distinct words of that length to the same value whenever `bound < 2^k`.

`faithful_memory_iff` says that an injective encoder of those words into values below `bound` exists if and only if `2^k ≤ bound`. The encoder in the positive direction is base-two evaluation.

`indistinguishable_after_repairs` says that a state fixed by a renaming stays fixed after every round of a deterministic update that commutes with the renaming. An observation that agrees at a site and at the image of that site then stays equal there.

`triangle_collision` specialises that fact to the one-step rotation of `Fin 3`. Sites `0` and `1` are distinct, and their reports agree after every round.

The Rust census is `code/rust/math/information_theory/succession/symmetric_repair_memory.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: decide whether fewer than `2^k` memory values can separate every binary word of length `k`. Comparison class: lengths `k` from `0` through `8`. Cost: the number of memory values. For `k` from `0` through `3`, every encoder into each bound below `2^k` is listed, and each listed encoder collides on two distinct words. For `k` from `4` through `8` the encoders are not listed. Unused values start at the bound and run out at word index `bound`, which is every assignment into that bound. Base-two evaluation separates the same words when the bound is `2^k` and when the bound is `2^k + 1`. Larger bounds are not scanned. The Lean biconditional for every length stays with Lean.
- Task: decide whether a rotation-fixed repair state, updated by a map that commutes with the one-step rotation, keeps equal reports at sites `0` and `1`. Comparison class: the eight states with a mark in `{0, 1}` at each of three sites, every commuting update on that carrier, and rounds `0` through `8`. Cost: the number of rounds. There are 256 commuting updates. The label at site `0` equals the label at site `1` on each checked round. The report that returns the site index separates those sites and is not equivariant, so a supplied indexed landmark stays a term. The Lean statement for every state space stays with Lean.

OWE-13 remains a priced obligation. The dossier is `dag/derivations/08_spine/der_16119_symmetric_repair_memory.md`. The Lean receipt is `dag/derivations/08_spine/evidence/lean_receipts/der_16119.json`.
