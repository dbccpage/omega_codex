# DER-16119: A symmetric repair preserves site collisions and full history needs exactly two to the k states

- **Statement** Every deterministic equivariant repair of a symmetric initial state preserves its site-report collisions, including on a rotated triangle. Every bounded encoder of full k-bit histories has a colliding pair below 2^k states. Binary evaluation attains that bound.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** DER-56 and DER-184 supply the OWE-13 reduction priced here. This node records the history collision, the exact memory bound, and the triangle report collision. It does not discharge OWE-13.
- **Counterexamples / Excluded Scope** countermodel: base-two evaluation is injective on the length-k words and takes values below `2^k`, so two distinct words need not collide once the bound is at least `2^k`. obstructs: `history_collision` without `bound < 2^k`. countermodel: the report that returns the site index separates `Fin 3` sites `0` and `1`, and it fails the observation law for the one-step rotation. obstructs: `triangle_collision` without an equivariant report. countermodel: a state with mark `1` only at site `0` is not fixed by the rotation, and its site marks differ at `0` and `1`. obstructs: `triangle_collision` without `rename s = s`. A supplied indexed landmark stays a term on OWE-13. The census is not a host-wide theorem.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/SymmetricRepairMemory.lean) · [Rust census](../../../code/rust/math/information_theory/succession/symmetric_repair_memory.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](evidence/lean_receipts/der_16119.json)

## Census

Let `n = 2^k`. The length-k words in the census are `toBits k j` for `j < n`. Each has length `k`, and base-two evaluation sends it back to `j`.

An encoder into `bound` values sends each of those words to a natural number below `bound`. For `bound < n`, a repeat-free assignment would need a fresh value at every word. The census starts with `bound` unused values and subtracts one for each word. At word index `bound` none remain, so that word repeats an earlier value. This count is checked for every `k` from `0` through `8` and every `bound < 2^k`. It is the whole of the "every encoder" check once the tables are too large to list.

For `k` from `0` through `3` the census also lists every table. Each listed table collides. The constant code, the remainder code, and the truncated identity are checked again for every census length and every positive bound below `2^k`. Each returns two distinct length-k words with the same code. At `bound = 0` there is no total encoder of a nonempty word set, so there is no separating encoder either. The census does not scan length `9` or above.

Base-two evaluation takes values below `2^k` and is injective on these words. The census checks that it separates them when the bound is `2^k` and when the bound is `2^k + 1`. A larger bound is not scanned. The same codes lie below every larger bound, but that is not a separate loop. For `k > 0` and bound `2^k - 1`, the word of value `2^k - 1` is not a bounded input to this encoder.

On the triangle the sites are `0`, `1`, and `2`. The one-step rotation sends `x` to `x + 1` in `Fin 3`, so `0` goes to `1`, `1` goes to `2`, and `2` goes to `0`. A census state is a mark in `{0, 1}` at each site: eight states. Rotating a state moves the mark at `x` to `x + 1`. Applying that rotation three times returns the state. The states it fixes are the two constant markings, and no others in the eight.

An update commutes with the rotation when `rename (update t) = update (rename t)` for every one of the eight states. The fixed states have two legal images each, and each of the two three-cycles is fixed by the image of one state, so there are `2 · 2 · 8 · 8 = 256` commuting updates. The census lists those 256 and checks them against all `8^8` tables. For each commuting update, each fixed start, and each round `r` from `0` through `8`, the reached state is still fixed. Its mark at site `0` equals its mark at site `1`. The same round also keeps the label report matched at `x` and at `x + 1`, which is this carrier's case of `indistinguishable_after_repairs`.

The report that returns the site index has different values at `0` and `1`. It fails `report (rename t) (x + 1) = report t x`. A state that is not fixed can already carry different marks at those two sites, and an update that sends every state to the mark-at-site-`0` state leaves the fixed start after one round. Those three failures are outside the hypotheses. A supplied indexed landmark stays a term.

The Lean file has those four theorems. The receipt `der_16119.json` records Lean 4.33.0, allows `propext` and `Quot.sound`, and lists `propext` and `Quot.sound` on `history_collision` and `faithful_memory_iff`, no further dependency on `indistinguishable_after_repairs`, and `propext` on `triangle_collision`. This note does not add a theorem, and it does not mark OWE-13 discharged.

## Atlas summary

Source: [der_16119_symmetric_repair_memory.md](atlas_summaries/der_16119_symmetric_repair_memory.md).

The Lean module `WitnessedDifference.SymmetricRepairMemory` states four results and no others.

`history_collision` says that an encoder of the binary words of length `k` into values below `bound` sends two distinct words of that length to the same value whenever `bound < 2^k`.

`faithful_memory_iff` says that an injective encoder of those words into values below `bound` exists if and only if `2^k ≤ bound`. The encoder in the positive direction is base-two evaluation.

`indistinguishable_after_repairs` says that a state fixed by a renaming stays fixed after every round of a deterministic update that commutes with the renaming. An observation that agrees at a site and at the image of that site then stays equal there.

`triangle_collision` specialises that fact to the one-step rotation of `Fin 3`. Sites `0` and `1` are distinct, and their reports agree after every round.

The Rust census is `code/rust/math/information_theory/succession/symmetric_repair_memory.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: decide whether fewer than `2^k` memory values can separate every binary word of length `k`. Comparison class: lengths `k` from `0` through `8`. Cost: the number of memory values. For `k` from `0` through `3`, every encoder into each bound below `2^k` is listed, and each listed encoder collides on two distinct words. For `k` from `4` through `8` the encoders are not listed. Unused values start at the bound and run out at word index `bound`, which is every assignment into that bound. Base-two evaluation separates the same words when the bound is `2^k` and when the bound is `2^k + 1`. Larger bounds are not scanned. The Lean biconditional for every length stays with Lean.
- Task: decide whether a rotation-fixed repair state, updated by a map that commutes with the one-step rotation, keeps equal reports at sites `0` and `1`. Comparison class: the eight states with a mark in `{0, 1}` at each of three sites, every commuting update on that carrier, and rounds `0` through `8`. Cost: the number of rounds. There are 256 commuting updates. The label at site `0` equals the label at site `1` on each checked round. The report that returns the site index separates those sites and is not equivariant, so a supplied indexed landmark stays a term. The Lean statement for every state space stays with Lean.

OWE-13 remains a priced obligation. The dossier is `dag/derivations/08_spine/der_16119_symmetric_repair_memory.md`. The Lean receipt is `dag/derivations/08_spine/evidence/lean_receipts/der_16119.json`.
